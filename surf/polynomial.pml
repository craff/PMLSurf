// Polynomials in x, y and z, such as x^2 + y^2 - 1.
include lib.bool
include lib.option
include lib.list
include lib.uint8
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.float32
include lib.float_string
include lib.string
include lib.chars
include lib.text
include lib.shader

type rec polynomial =
  [ X ; Y ; Z ; Number of finite ; Sum of { left : polynomial ; right : polynomial } ; Minus of { left : polynomial ; right : polynomial }
  ; Product of { left : polynomial ; right : polynomial } ; Power of { base : polynomial ; exponent : uint64 } ]

//// Values //////////////////////////////////////////////////////////////////

// A value and its derivative. Each intermediate result is computed once: otherwise, the text of the program would double at each product.
type dual⟨v⟩ = { f : v ; d : v }
type numbers⟨v⟩ = { num : finite ⇒ v ; add : v ⇒ v ⇒ v ; sub : v ⇒ v ⇒ v ; mul : v ⇒ v ⇒ v }
type sharing⟨v,q⟩ = v ⇒ (v ⇒ q) ⇒ q
val product : ∀v q, numbers⟨v⟩ ⇒ sharing⟨v,q⟩ ⇒ dual⟨v⟩ ⇒ dual⟨v⟩ ⇒ (dual⟨v⟩ ⇒ q) ⇒ q = fun o share a b k {
  share (o.mul a.f b.f) (fun f { share (o.add (o.mul a.d b.f) (o.mul a.f b.d)) (fun d { k { f = f, d = d } }) }) }
val rec power : ∀v q, ∀o, sized64⟨o⟩ ⇒ numbers⟨v⟩ ⇒ sharing⟨v,q⟩ ⇒ dual⟨v⟩ ⇒ (dual⟨v⟩ ⇒ q) ⇒ q = fun n o share a k {
  case n {
    0u64     → k { f = o.num 1f32, d = o.num 0f32 }
    n + 1u64 → if n.int =? 0u64 { k a } else { power n o share a (fun b { product o share a b k }) } } }
val rec value : ∀v q, numbers⟨v⟩ ⇒ sharing⟨v,q⟩ ⇒ polynomial ⇒ dual⟨v⟩ ⇒ dual⟨v⟩ ⇒ dual⟨v⟩ ⇒ (dual⟨v⟩ ⇒ q) ⇒ q = fun o share e x y z k {
  let v, q such that k : dual⟨v⟩ ⇒ q;
  let both = fun l r f { value o share l x y z (fun a { value o share r x y z (fun b { f a b }) }) };
  case e {
    X → k x | Y → k y | Z → k z | Number[c] → k { f = o.num c, d = o.num 0f32 }
    Sum[r]     → both r.left r.right (fun (a:dual⟨v⟩) (b:dual⟨v⟩) { k { f = o.add a.f b.f, d = o.add a.d b.d } })
    Minus[r]   → both r.left r.right (fun (a:dual⟨v⟩) (b:dual⟨v⟩) { k { f = o.sub a.f b.f, d = o.sub a.d b.d } })
    Product[r] → both r.left r.right (fun a b { product o share a b k })
    Power[r]   → value o share r.base x y z (fun a { power (sized r.exponent) o share a k }) } }

//// Reading /////////////////////////////////////////////////////////////////

val sum_of : polynomial ⇒ polynomial ⇒ polynomial = fun a b { Sum[{ left = a, right = b }] }
val difference : polynomial ⇒ polynomial ⇒ polynomial = fun a b { Minus[{ left = a, right = b }] }
val product_of : polynomial ⇒ polynomial ⇒ polynomial = fun a b { Product[{ left = a, right = b }] }
// What is read from a place, or the place of the error.
type parsed = [ Wrong of uint64 ; Read of { value : polynomial ; next : uint64 } ]
// What is expected: the rules of a grammar, and the same after a first part.
type goal = [ Sums ; More_terms of polynomial ; Products ; More_factors of polynomial ; Powers ; Atom ]
val skip_blanks : str ⇒ uint64 ⇒ uint64 = fun t i { skip is_blank t i }
val in_float : char ⇒ bool = fun c { is_digit c || c =?₈ '.' }
val begins_atom : char ⇒ bool = fun c { in_float c || c =?₈ 'x' || c =?₈ 'y' || c =?₈ 'z' || c =?₈ '(' }
val rec parse : ∀o, sized64⟨o⟩ ⇒ str ⇒ goal ⇒ uint64 ⇒ parsed = fun k t g i {
  let i = skip_blanks t i; let c = at t i;
  case k {
    0u64     → Wrong[i]
    k + 1u64 →
      case g {
        Sums            → case parse k t Products i { Wrong[i] → Wrong[i] | Read[r] → parse k t More_terms[r.value] r.next }
        More_terms[a]   →
          if c =?₈ '+' { case parse k t Products (i + 1u64) { Wrong[i] → Wrong[i]
                         | Read[r] → parse k t More_terms[sum_of a r.value] r.next } } else {
          if c =?₈ '-' { case parse k t Products (i + 1u64) { Wrong[i] → Wrong[i]
                         | Read[r] → parse k t More_terms[difference a r.value] r.next } } else {
            Read[{ value = a, next = i }] } }
        Products        → case parse k t Powers i { Wrong[i] → Wrong[i] | Read[r] → parse k t More_factors[r.value] r.next }
        More_factors[a] →
          if c =?₈ '*' || begins_atom c {
            case parse k t Powers (if c =?₈ '*' { i + 1u64 } else { i }) { Wrong[i] → Wrong[i]
              | Read[r] → parse k t More_factors[product_of a r.value] r.next }
          } else { Read[{ value = a, next = i }] }
        Powers          →
          case parse k t Atom i {
            Wrong[i] → Wrong[i]
            Read[r]  →
              let j = skip_blanks t r.next;
              if at t j =?₈ '^' {
                let a = skip_blanks t (j + 1u64); let b = skip is_digit t a; let n = read_number 10u64 t a;
                if a =? b || 20u64 < n { Wrong[a] } else { Read[{ value = Power[{ base = r.value, exponent = n }], next = b }] }
              } else { Read[{ value = r.value, next = j }] } }
        Atom            →
          if c =?₈ 'x' { Read[{ value = X, next = i + 1u64 }] } else { if c =?₈ 'y' { Read[{ value = Y, next = i + 1u64 }] } else {
          if c =?₈ 'z' { Read[{ value = Z, next = i + 1u64 }] } else {
          if c =?₈ '-' { case parse k t Powers (i + 1u64) { Wrong[i] → Wrong[i]
                         | Read[r] → Read[{ value = difference Number[0f32] r.value, next = r.next }] } } else {
          if c =?₈ '(' {
            case parse k t Sums (i + 1u64) { Wrong[i] → Wrong[i]
              | Read[r] → let j = skip_blanks t r.next; if at t j =?₈ ')' { Read[{ value = r.value, next = j + 1u64 }] } else { Wrong[j] } }
          } else {
            let j = skip in_float t i;
            case f32_of_string (part_of t i j) {
              None → Wrong[i] | Some[x] → if i < j && is_finite x { Read[{ value = Number[x], next = j }] } else { Wrong[i] } } } } } } } } } }
val parse_all : str ⇒ parsed = fun t {
  case parse (sized (100u64 + 10u64 * length t)) t Sums 0u64 {
    Wrong[i] → Wrong[i] | Read[r] → if r.next =? length t { Read[r] } else { Wrong[r.next] } } }

// What the shader computes at each point: a function of x, y and z, whose other numbers are given for each picture.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_rec
include lib.float32
include lib.shader
include surf.term

type rec shape =
  [ X ; Y ; Z ; Given of uint64 ; Sum of { left : shape ; right : shape } ; Difference of { left : shape ; right : shape }
  ; Product of { left : shape ; right : shape } ; Quotient of { left : shape ; right : shape } ; Raised of { base : shape ; exponent : uint64 }
  ; Function of { function : function ; argument : shape } ]

//// From a term /////////////////////////////////////////////////////////////

// The numbers that the program has to compute, the last one at the beginning.
type given = { terms : list⟨term⟩ ; count : uint64 }
type shaped = [ Not_shape ; Shaped of { shape : shape ; given : given } ]
val give : term ⇒ given ⇒ given = fun t g { { terms = t :: g.terms, count = g.count + 1u64 } }
val rec shape_of : term ⇒ given ⇒ shaped = fun t g {
  if is_given t { Shaped[{ shape = Given[g.count], given = give t g }] } else {
    let two : shaped ⇒ (given ⇒ shaped) ⇒ (shape ⇒ shape ⇒ shape) ⇒ shaped = fun a b f {
      case a { Not_shape → Not_shape | Shaped[r] → case b r.given { Not_shape → Not_shape | Shaped[s] → Shaped[{ shape = f r.shape s.shape, given = s.given }] } } };
    case t {
      X → Shaped[{ shape = X, given = g }] | Y → Shaped[{ shape = Y, given = g }] | Z → Shaped[{ shape = Z, given = g }]
      Plus[r] → two (shape_of r.left g) (fun g { shape_of r.right g }) (fun a b { Sum[{ left = a, right = b }] }) | Minus[r] → two (shape_of r.left g) (fun g { shape_of r.right g }) (fun a b { Difference[{ left = a, right = b }] })
      Times[r] → two (shape_of r.left g) (fun g { shape_of r.right g }) (fun a b { Product[{ left = a, right = b }] }) | Over[r] → two (shape_of r.left g) (fun g { shape_of r.right g }) (fun a b { Quotient[{ left = a, right = b }] })
      Power[r] → case shape_of r.base g { Not_shape → Not_shape | Shaped[s] → Shaped[{ shape = Raised[{ base = s.shape, exponent = r.exponent }], given = s.given }] }
      Apply[r] → case shape_of r.argument g { Not_shape → Not_shape | Shaped[s] → Shaped[{ shape = Function[{ function = r.function, argument = s.shape }], given = s.given }] }
      Time → ✂ | Camera[_] → ✂ | Constant[_] → ✂ | Argument[_] → ✂ } } }

val largest_of : uint64 ⇒ uint64 ⇒ uint64 = fun a b { if a ≤ b { b } else { a } }
// The greatest number of zeros on a line. There is no limit with the functions: this is only for the number of transparent layers.
val rec degree_of : shape ⇒ uint64 = fun e {
  case e {
    X → 1u64 | Y → 1u64 | Z → 1u64 | Given[_] → 0u64
    Sum[r]        → largest_of (degree_of r.left) (degree_of r.right)
    Difference[r] → largest_of (degree_of r.left) (degree_of r.right)
    Product[r]    → degree_of r.left + degree_of r.right
    Quotient[r]   → degree_of r.left + degree_of r.right
    Raised[r]     → degree_of r.base * r.exponent
    Function[r]   → 4u64 } }

//// Values //////////////////////////////////////////////////////////////////

// A value and its derivative. Each intermediate result is computed once: otherwise, the text of the program would double at each product.
type dual⟨v⟩ = { f : v ; d : v }
type sharing⟨v,q⟩ = v ⇒ (v ⇒ q) ⇒ q
val product : ∀v b p q, ops⟨v,b,p⟩ ⇒ sharing⟨v,q⟩ ⇒ dual⟨v⟩ ⇒ dual⟨v⟩ ⇒ (dual⟨v⟩ ⇒ q) ⇒ q = fun o share a b k {
  share (o.mul a.f b.f) (fun f { share (o.add (o.mul a.d b.f) (o.mul a.f b.d)) (fun d { k { f = f, d = d } }) }) }
// No division by zero: the value is then very large.
val quotient : ∀v b p q, ops⟨v,b,p⟩ ⇒ sharing⟨v,q⟩ ⇒ dual⟨v⟩ ⇒ dual⟨v⟩ ⇒ (dual⟨v⟩ ⇒ q) ⇒ q = fun o share a b k {
  let tiny = o.num 0.00000000000000000001f32; let bad = o.leq (o.mul b.f b.f) (o.mul tiny tiny);
  share (o.div (o.num 1f32) (o.choose bad tiny b.f)) (fun i { share (o.mul a.f i) (fun f {
  share (o.mul i (o.sub a.d (o.mul f b.d))) (fun d { k { f = f, d = d } }) }) }) }
val rec power : ∀v b p q, ∀o, sized64⟨o⟩ ⇒ ops⟨v,b,p⟩ ⇒ sharing⟨v,q⟩ ⇒ dual⟨v⟩ ⇒ (dual⟨v⟩ ⇒ q) ⇒ q = fun n o share a k {
  case n {
    0u64     → k { f = o.num 1f32, d = o.num 0f32 }
    n + 1u64 → if n.int =? 0u64 { k a } else { power n o share a (fun b { product o share a b k }) } } }
// The value and the derivative of a function. The root and the logarithm have no slope at 0: it is then very large.
val call_dual : ∀v b p q, ops⟨v,b,p⟩ ⇒ sharing⟨v,q⟩ ⇒ function ⇒ dual⟨v⟩ ⇒ (dual⟨v⟩ ⇒ q) ⇒ q = fun o share f a k {
  let one = o.num 1f32; let tiny = o.num 0.0000000001f32; let x = a.f; let minus = fun x { o.sub (o.num 0f32) x };
  let positive = fun x { o.choose (o.leq tiny x) x tiny };
  let found = fun y slope { share y (fun y { share (o.mul a.d (slope y)) (fun d { k { f = y, d = d } }) }) };
  case f {
    Sine        → found (o.call Sine x) (fun _ { o.call Cosine x })
    Cosine      → found (o.call Cosine x) (fun _ { minus (o.call Sine x) })
    Tangent     → found (o.call Tangent x) (fun y { o.add one (o.mul y y) })
    Arc_sine    → found (o.call Arc_sine x) (fun _ { o.div one (o.sqrt (positive (o.sub one (o.mul x x)))) })
    Arc_cosine  → found (o.call Arc_cosine x) (fun _ { minus (o.div one (o.sqrt (positive (o.sub one (o.mul x x))))) })
    Arc_tangent → found (o.call Arc_tangent x) (fun _ { o.div one (o.add one (o.mul x x)) })
    Exponential → found (o.call Exponential x) (fun y { y })
    Logarithm   → found (o.call Logarithm (positive x)) (fun _ { o.div one (positive x) })
    Root        → found (o.sqrt (positive x)) (fun y { o.div (o.num 0.5f32) y }) } }

val rec value : ∀v b p q, ops⟨v,b,p⟩ ⇒ (uint64 ⇒ v) ⇒ sharing⟨v,q⟩ ⇒ shape ⇒ dual⟨v⟩ ⇒ dual⟨v⟩ ⇒ dual⟨v⟩ ⇒ (dual⟨v⟩ ⇒ q) ⇒ q =
  fun o given share e x y z k {
    let v, q such that k : dual⟨v⟩ ⇒ q;
    let both = fun l r f { value o given share l x y z (fun a { value o given share r x y z (fun b { f a b }) }) };
    case e {
      X → k x | Y → k y | Z → k z | Given[i] → k { f = given i, d = o.num 0f32 }
      Sum[r]        → both r.left r.right (fun (a:dual⟨v⟩) (b:dual⟨v⟩) { k { f = o.add a.f b.f, d = o.add a.d b.d } })
      Difference[r] → both r.left r.right (fun (a:dual⟨v⟩) (b:dual⟨v⟩) { k { f = o.sub a.f b.f, d = o.sub a.d b.d } })
      Product[r]    → both r.left r.right (fun a b { product o share a b k })
      Quotient[r]   → both r.left r.right (fun a b { quotient o share a b k })
      Raised[r]     → value o given share r.base x y z (fun a { power (sized r.exponent) o share a k })
      Function[r]   → value o given share r.argument x y z (fun a { call_dual o share r.function a k }) } }
val rec is_polynomial : shape ⇒ bool = fun e {
  case e {
    X → true | Y → true | Z → true | Given[_] → true | Quotient[_] → false | Function[_] → false | Raised[r] → is_polynomial r.base
    Sum[r] → is_polynomial r.left && is_polynomial r.right | Difference[r] → is_polynomial r.left && is_polynomial r.right
    Product[r] → is_polynomial r.left && is_polynomial r.right } }
// A polynomial of degree 1 or 2: a plane, a sphere, a cone… Its zeros on a line have a formula.
val is_quadric : shape ⇒ bool = fun e { degree_of e ≤ 2u64 && is_polynomial e }

// The meaning of an expression: the names of the scene are replaced by what they are, and what does not depend on x, y and z is computed by
// the program for each time.
include lib.bool
include lib.option
include lib.list
include lib.uint8
include lib.uint64
include lib.uint64_proofs
include lib.uint64_rec
include lib.float64
include lib.float_string
include lib.functions
include lib.string
include lib.chars
include lib.array
include lib.text
include surf.expression

type function = [ Sine ; Cosine ; Tangent ; Arc_sine ; Arc_cosine ; Arc_tangent ; Exponential ; Logarithm ; Root ]
// [Argument] is for the definitions: its number, from 0. [Camera] is a number of [moment]: the scene cannot name it.
type rec term =
  [ X ; Y ; Z ; Time ; Camera of uint64 ; Constant of float64 ; Argument of uint64 ; Apply of { function : function ; argument : term }
  ; Plus of { left : term ; right : term } ; Minus of { left : term ; right : term } ; Times of { left : term ; right : term }
  ; Over of { left : term ; right : term } ; Power of { base : term ; exponent : uint64 } ]

//// Names ///////////////////////////////////////////////////////////////////

val rec same_chars : chars ⇒ chars ⇒ bool = fun a b {
  case a { [] → case b { [] → true | _ :: _ → false } | c :: a → case b { [] → false | d :: b → c =?₈ d && same_chars a b } } }
val is_str : chars ⇒ str ⇒ bool = fun a s { same_chars a (to_chars s) }
val rec only_digits : chars ⇒ bool = fun a { case a { [] → true | c :: a → is_digit c && only_digits a } }
val no_more : ∀a, list⟨a⟩ ⇒ bool = fun l { case l { [] → true | _ :: _ → false } }
val function_named : chars ⇒ option⟨function⟩ = fun n {
  let f : str ⇒ bool = fun s { is_str n s };
  if f "sin" { Some[Sine] } else { if f "cos" { Some[Cosine] } else { if f "tan" { Some[Tangent] } else { if f "asin" { Some[Arc_sine] } else {
  if f "acos" { Some[Arc_cosine] } else { if f "atan" { Some[Arc_tangent] } else { if f "exp" { Some[Exponential] } else { if f "log" { Some[Logarithm] } else {
  if f "sqrt" { Some[Root] } else { None } } } } } } } } } }

//// From an expression to a term ////////////////////////////////////////////

// The terms of the definitions do not use other definitions any more. A definition may have several values, such as a point, the first one at the end.
type definition = { name : chars ; arity : uint64 ; body : list⟨term⟩ }
// The names of the arguments of the definition that is being read.
type names = { definitions : list⟨definition⟩ ; arguments : list⟨chars⟩ }
type resolved⟨a⟩ = [ Bad of { reason : str ; name : chars } ; Fine of a ]
val bad : ∀a, str ⇒ chars ⇒ resolved⟨a⟩ = fun s n { Bad[{ reason = s, name = n }] }

val rec find_definition : list⟨definition⟩ ⇒ chars ⇒ option⟨definition⟩ = fun l n {
  case l { [] → None | d :: l → if same_chars d.name n { Some[d] } else { find_definition l n } } }
val rec place_of : list⟨chars⟩ ⇒ chars ⇒ uint64 ⇒ option⟨uint64⟩ = fun l n i {
  case l { [] → None | a :: l → if same_chars a n { Some[i] } else { place_of l n (i + 1u64) } } }
val rec nth_term : list⟨term⟩ ⇒ uint64 ⇒ term = fun l i { case l { [] → Constant[0f64] | t :: l → if i =? 0u64 { t } else { nth_term l (i - 1u64) } } }
val rec count_terms : list⟨term⟩ ⇒ uint64 = fun l { case l { [] → 0u64 | _ :: l → 1u64 + count_terms l } }
// The body of a definition, with these arguments.
val rec instance : list⟨term⟩ ⇒ term ⇒ term = fun l t {
  case t {
    X → X | Y → Y | Z → Z | Time → Time | Camera[i] → Camera[i] | Constant[c] → Constant[c] | Argument[i] → nth_term l i
    Apply[r] → Apply[{ function = r.function, argument = instance l r.argument }] | Power[r] → Power[{ base = instance l r.base, exponent = r.exponent }]
    Plus[r]  → Plus[{ left = instance l r.left, right = instance l r.right }] | Minus[r] → Minus[{ left = instance l r.left, right = instance l r.right }]
    Times[r] → Times[{ left = instance l r.left, right = instance l r.right }] | Over[r] → Over[{ left = instance l r.left, right = instance l r.right }] } }

// Several expressions are several terms, the first one at the end.
val rec resolve : names ⇒ expression ⇒ resolved⟨list⟨term⟩⟩ = fun s e {
  let one : term ⇒ resolved⟨list⟨term⟩⟩ = fun t { Fine[t :: []] };
  let both : resolved⟨list⟨term⟩⟩ ⇒ resolved⟨list⟨term⟩⟩ ⇒ (term ⇒ term ⇒ term) ⇒ resolved⟨list⟨term⟩⟩ = fun a b f {
    case a { Bad[r] → Bad[r] | Fine[l] → case b { Bad[r] → Bad[r] | Fine[m] →
      case l { [] → bad "nothing" [] | t :: k → case m { [] → bad "nothing" [] | u :: n →
        if no_more k && no_more n { one (f t u) } else { bad "an operation on several numbers" [] } } } } } };
  case e {
    Number[n]   → case f64_of_string (of_chars n) { None → bad "not a number" n | Some[c] → one Constant[c] }
    Text[n]     → bad "a text is not a number" n
    Equation[_] → bad "an equation is not a number" []
    Variable[n] →
      case place_of s.arguments n 0u64 { Some[i] → one Argument[i] | None →
        case find_definition s.definitions n {
          Some[d] → if d.arity =? 0u64 { Fine[d.body] } else { bad "arguments are missing for" n }
          None    →
            if is_str n "x" { one X } else { if is_str n "y" { one Y } else { if is_str n "z" { one Z } else { if is_str n "time" { one Time } else {
            if is_str n "pi" { one Constant[pi] } else { bad "nothing is called" n } } } } } } }
    Call[c] →
      case resolve s c.argument { Bad[r] → Bad[r] | Fine[l] →
        case find_definition s.definitions c.name {
          Some[d] → if d.arity =? count_terms l { let m = rev_app l []; Fine[map (instance m) d.body] } else { bad "a wrong number of arguments for" c.name }
          None    → case function_named c.name { None → bad "no function is called" c.name | Some[f] →
            case l { [] → bad "nothing" [] | t :: k → if no_more k { one Apply[{ function = f, argument = t }] } else { bad "only one argument for" c.name } } } } }
    Several[r] →
      case resolve s r.left { Bad[r] → Bad[r] | Fine[l] → case resolve s r.right { Bad[r] → Bad[r] | Fine[m] → Fine[app m l] } }
    Sum[r]        → both (resolve s r.left) (resolve s r.right) (fun a b { Plus[{ left = a, right = b }] })
    Difference[r] → both (resolve s r.left) (resolve s r.right) (fun a b { Minus[{ left = a, right = b }] })
    Product[r]    → both (resolve s r.left) (resolve s r.right) (fun a b { Times[{ left = a, right = b }] })
    Quotient[r]   → both (resolve s r.left) (resolve s r.right) (fun a b { Over[{ left = a, right = b }] })
    Opposite[a]   → both (one Constant[0f64]) (resolve s a) (fun a b { Minus[{ left = a, right = b }] })
    Power[r]      →
      let n = read_number 10u64 (of_chars r.exponent) 0u64;
      if 50u64 < n || not (only_digits r.exponent) { bad "an exponent is a whole number, at most 50, and not" r.exponent }
      else { both (resolve s r.base) (one Constant[0f64]) (fun a b { Power[{ base = a, exponent = n }] }) } } }

//// The value at a time /////////////////////////////////////////////////////

val apply_function : function ⇒ float64 ⇒ float64 = fun f x {
  case f { Sine → sin x | Cosine → cos x | Tangent → tan x | Arc_sine → asin x | Arc_cosine → acos x | Arc_tangent → atan x | Exponential → exp x
           Logarithm → log x | Root → f64_sqrt x } }
val rec power64 : ∀o, sized64⟨o⟩ ⇒ float64 ⇒ float64 = fun n x { case n { 0u64 → 1f64 | n + 1u64 → x *ᶠ power64 n x } }
// The size of a pixel at the point (x, y, z) is base + x right + y up + z front: it grows with the distance to the eye.
type moment = { time : float64 ; base : float64 ; right : float64 ; up : float64 ; front : float64 }
val at_time : float64 ⇒ moment = fun time { { time = time, base = 0f64, right = 0f64, up = 0f64, front = 0f64 } }
// x, y and z are 0.
val rec value_at : moment ⇒ term ⇒ float64 = fun time t {
  case t {
    X → 0f64 | Y → 0f64 | Z → 0f64 | Argument[_] → 0f64 | Time → time.time | Constant[c] → c
    Camera[i] → if i =? 0u64 { time.base } else { if i =? 1u64 { time.right } else { if i =? 2u64 { time.up } else { time.front } } }
    Apply[r] → apply_function r.function (value_at time r.argument) | Power[r] → power64 (sized r.exponent) (value_at time r.base)
    Plus[r]  → value_at time r.left +ᶠ value_at time r.right | Minus[r] → value_at time r.left -ᶠ value_at time r.right
    Times[r] → value_at time r.left *ᶠ value_at time r.right | Over[r]  → value_at time r.left /ᶠ value_at time r.right } }
// Is this the same number at all the points?
val rec is_given : term ⇒ bool = fun t {
  case t {
    X → false | Y → false | Z → false | Argument[_] → true | Time → true | Camera[_] → true | Constant[_] → true | Apply[r] → is_given r.argument | Power[r] → is_given r.base
    Plus[r]  → is_given r.left && is_given r.right | Minus[r] → is_given r.left && is_given r.right
    Times[r] → is_given r.left && is_given r.right | Over[r]  → is_given r.left && is_given r.right } }

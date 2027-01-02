// The expressions of a scene, as a list of tokens. The tokens are read one by one, with a stack for what is not finished: so the reader has no
// other recursion. It is proved that an expression that is written is read again as the same one.
include lib.bool
include lib.list
include lib.uint8
include lib.string
include lib.chars

type token = [ Digits of chars ; Name of chars ; Quoted of chars ; Plus ; Minus ; Star ; Slash ; Hat ; Comma ; Open ; Close
             ; Equal ; End ; Left_brace ; Right_brace ; Unknown ]
// A number keeps its text. Several expressions between parentheses are one: (a, b, c) is ((a, b), c), and it is also the argument of a function.
type rec expression =
  [ Number of chars ; Variable of chars ; Text of chars ; Call of { name : chars ; argument : expression }
  ; Several of { left : expression ; right : expression } ; Equation of { left : expression ; right : expression }
  ; Sum of { left : expression ; right : expression } ; Difference of { left : expression ; right : expression }
  ; Product of { left : expression ; right : expression } ; Quotient of { left : expression ; right : expression }
  ; Opposite of expression ; Power of { base : expression ; exponent : chars } ]

//// Reading /////////////////////////////////////////////////////////////////

// What was read before a value: in (u, v = a + b * - c, this is u, v, a, b and the sign.
type parts = [ No_part ; Then of expression ]
type sides = [ No_side ; Equals of expression ]
type terms = [ No_term ; Add_to of expression ; Take_from of expression ]
type factors = [ No_factor ; Times of expression ; Over of expression ]
type before = { parts : parts ; sides : sides ; terms : terms ; factors : factors ; negative : bool }
val nothing_before : before = { parts = No_part, sides = No_side, terms = No_term, factors = No_factor, negative = false }
val factor_of : before ⇒ expression ⇒ expression = fun b e {
  let e : expression = if b.negative { Opposite[e] } else { e };
  case b.factors { No_factor → e | Times[a] → Product[{ left = a, right = e }] | Over[a] → Quotient[{ left = a, right = e }] } }
val term_of : before ⇒ expression ⇒ expression = fun b e {
  let e = factor_of b e;
  case b.terms { No_term → e | Add_to[a] → Sum[{ left = a, right = e }] | Take_from[a] → Difference[{ left = a, right = e }] } }
val side_of : before ⇒ expression ⇒ expression = fun b e {
  let e = term_of b e; case b.sides { No_side → e | Equals[a] → Equation[{ left = a, right = e }] } }
val whole_of : before ⇒ expression ⇒ expression = fun b e {
  let e = side_of b e; case b.parts { No_part → e | Then[a] → Several[{ left = a, right = e }] } }

// The parentheses that are open, with what was before.
type opened = [ Group of before ; Function of { before : before ; name : chars } ]
// A value is expected, or it was just read. A name may be the one of a function, and there is an exponent after ^.
type reading = [ Expected of before ; After of { before : before ; value : expression } ; Named of { before : before ; name : chars }
             ; Raised of { before : before ; value : expression } ]
// What one token does. [Stop] is for a token that is not in an expression.
type move = [ Go of { place : reading ; stack : list⟨opened⟩ } ; Stop ; Fail ]
val go : reading ⇒ list⟨opened⟩ ⇒ move = fun p s { Go[{ place = p, stack = s }] }
val after : before ⇒ expression ⇒ list⟨opened⟩ ⇒ move = fun b v s { go After[{ before = b, value = v }] s }
val expect : parts ⇒ sides ⇒ terms ⇒ factors ⇒ bool ⇒ list⟨opened⟩ ⇒ move = fun p q t f n s { go Expected[{ parts = p, sides = q, terms = t, factors = f, negative = n }] s }
val step_expected : before ⇒ list⟨opened⟩ ⇒ token ⇒ move = fun b s t {
  case t {
    Digits[n] → after b Number[n] s
    Quoted[n] → after b Text[n] s
    Name[n]   → go Named[{ before = b, name = n }] s
    Open      → go Expected[nothing_before] (Group[b] :: s)
    Minus     → if b.negative { Fail } else { expect b.parts b.sides b.terms b.factors true s }
    _         → Fail } }
val step_after : before ⇒ expression ⇒ list⟨opened⟩ ⇒ token ⇒ move = fun b v s t {
  case t {
    Comma → expect Then[whole_of b v] No_side No_term No_factor false s
    Equal → case b.sides { No_side → expect b.parts Equals[term_of b v] No_term No_factor false s | Equals[_] → Fail }
    Plus  → expect b.parts b.sides Add_to[term_of b v] No_factor false s
    Minus → expect b.parts b.sides Take_from[term_of b v] No_factor false s
    Star  → expect b.parts b.sides b.terms Times[factor_of b v] false s
    Slash → expect b.parts b.sides b.terms Over[factor_of b v] false s
    Hat   → go Raised[{ before = b, value = v }] s
    Close →
      case s { [] → Stop | o :: s →
        case o { Group[c] → after c (whole_of b v) s | Function[f] → after f.before Call[{ name = f.name, argument = whole_of b v }] s } }
    _     → Stop } }
val step : reading ⇒ list⟨opened⟩ ⇒ token ⇒ move = fun p s t {
  case p {
    Expected[b] → step_expected b s t
    After[r]    → step_after r.before r.value s t
    Named[r]    → case t { Open → go Expected[nothing_before] (Function[{ before = r.before, name = r.name }] :: s) | _ → step_after r.before Variable[r.name] s t }
    Raised[r]   → case t { Digits[n] → after r.before Power[{ base = r.value, exponent = n }] s | _ → Fail } } }

type read⟨a⟩ = [ Wrong ; Read of { value : a ; rest : list⟨token⟩ } ]
// The value at the end, if all the parentheses are closed.
val finish : reading ⇒ list⟨opened⟩ ⇒ list⟨token⟩ ⇒ read⟨expression⟩ = fun p s l {
  case s { _ :: _ → Wrong | [] →
    case p {
      After[r] → Read[{ value = whole_of r.before r.value, rest = l }]
      Named[r] → Read[{ value = whole_of r.before Variable[r.name], rest = l }]
      Expected[_] → Wrong | Raised[_] → Wrong } } }
val rec read_from : reading ⇒ list⟨opened⟩ ⇒ list⟨token⟩ ⇒ read⟨expression⟩ = fun p s l {
  case l { [] → finish p s [] | t :: l →
    case step p s t { Go[r] → read_from r.place r.stack l | Stop → finish p s (t :: l) | Fail → Wrong } } }
val read_expression : list⟨token⟩ ⇒ read⟨expression⟩ = fun l { read_from Expected[nothing_before] [] l }

//// Writing /////////////////////////////////////////////////////////////////

// How much an expression holds together.
type level = [ Lists ; Equations ; Sums ; Products ; Signs ; Powers ; Atoms ]
val level_of : expression ⇒ level = fun e {
  case e {
    Several[_] → Lists | Equation[_] → Equations | Sum[_] → Sums | Difference[_] → Sums | Product[_] → Products | Quotient[_] → Products | Opposite[_] → Signs
    Power[_] → Powers | Number[_] → Atoms | Variable[_] → Atoms | Text[_] → Atoms | Call[_] → Atoms } }
// Is the first one before the second one in this list?
val lower : level ⇒ level ⇒ bool = fun a b {
  case b {
    Lists     → false
    Equations → case a { Lists → true | _ → false }
    Sums      → case a { Lists → true | Equations → true | _ → false }
    Products  → case a { Lists → true | Equations → true | Sums → true | _ → false }
    Signs     → case a { Lists → true | Equations → true | Sums → true | Products → true | _ → false }
    Powers    → case a { Powers → false | Atoms → false | _ → true }
    Atoms     → case a { Atoms → false | _ → true } } }
// The tokens of [e] before [l], with parentheses if they are needed at the level [n].
val rec write : level ⇒ expression ⇒ list⟨token⟩ ⇒ list⟨token⟩ = fun n e l {
  let low = lower (level_of e) n;
  let inside : list⟨token⟩ ⇒ list⟨token⟩ = fun l {
    case e {
      Number[t] → Digits[t] :: l | Variable[t] → Name[t] :: l | Text[t] → Quoted[t] :: l
      Call[c]       → Name[c.name] :: Open :: write Lists c.argument (Close :: l)
      Several[r]    → write Lists r.left (Comma :: write Equations r.right l)
      Equation[r]   → write Sums r.left (Equal :: write Sums r.right l)
      Sum[r]        → write Sums r.left (Plus :: write Products r.right l)
      Difference[r] → write Sums r.left (Minus :: write Products r.right l)
      Product[r]    → write Products r.left (Star :: write Signs r.right l)
      Quotient[r]   → write Products r.left (Slash :: write Signs r.right l)
      Opposite[a]   → Minus :: write Powers a l
      Power[r]      → let x : token = Digits[r.exponent]; write Atoms r.base (Hat :: x :: l) } };
  if low { Open :: inside (Close :: l) } else { inside l } }

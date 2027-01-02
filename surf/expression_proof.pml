// An expression that is written is read again as the same one.
include lib.bool
include lib.list
include lib.chars
include surf.expression

// The place after the value [e], and before a value, when [p], [t], [f] and [n] were read before.
val placed : parts ⇒ sides ⇒ terms ⇒ factors ⇒ bool ⇒ expression ⇒ reading = fun p q t f n e {
  After[{ before = { parts = p, sides = q, terms = t, factors = f, negative = n }, value = e }] }
val waiting : parts ⇒ sides ⇒ terms ⇒ factors ⇒ bool ⇒ reading = fun p q t f n { Expected[{ parts = p, sides = q, terms = t, factors = f, negative = n }] }

// The tokens that can follow an expression of this level, and the ones that can follow a name that is not a function.
val is_after : level ⇒ token ⇒ bool = fun n t {
  case t {
    Digits[_] → false | Name[_] → false | Quoted[_] → false | Hat → false | Open → false
    Star → case n { Lists → false | Equations → false | Sums → false | _ → true } | Slash → case n { Lists → false | Equations → false | Sums → false | _ → true }
    Plus → case n { Lists → false | Equations → false | _ → true } | Minus → case n { Lists → false | Equations → false | _ → true }
    Equal → case n { Lists → false | Equations → false | _ → true }
    _ → true } }
val follows : level ⇒ list⟨token⟩ ⇒ bool = fun n l { case l { [] → true | t :: _ → is_after n t } }
val not_open : list⟨token⟩ ⇒ bool = fun l { case l { [] → true | t :: _ → case t { Open → false | _ → true } } }

//// What was read before can be put in the value /////////////////////////////

val sign_law : ∀p∈parts, ∀q∈sides, ∀t∈terms, ∀f∈factors, ∀e∈expression, ∀s∈list⟨opened⟩, ∀l∈list⟨token⟩, follows Signs l ⇒
    read_from (placed p q t f true e) s l ≡ read_from (placed p q t f false Opposite[e]) s l = fun p q t f e s l _ {
  let b : before = { parts = p, sides = q, terms = t, factors = f, negative = false }; let o = Opposite[e];
  let u = factor_of b o; let v = term_of b o; let z = side_of b o; let w = whole_of b o;
  case l { [] → case s { [] → qed | _ :: _ → qed } | x :: l →
    case x {
      Digits[_] → qed | Name[_] → qed | Quoted[_] → qed | Hat → qed | Open → qed
      Close → case s { [] → qed | o :: _ → case o { Group[_] → qed | Function[_] → qed } }
      Plus → qed | Minus → qed | Star → qed | Slash → qed | Comma → qed
      Equal → case q { No_side → qed | Equals[_] → qed } | End → case s { [] → qed | _ :: _ → qed }
      Left_brace → case s { [] → qed | _ :: _ → qed } | Right_brace → case s { [] → qed | _ :: _ → qed }
      Unknown → case s { [] → qed | _ :: _ → qed } } } }
val times_law : ∀p∈parts, ∀q∈sides, ∀t∈terms, ∀a e∈expression, ∀s∈list⟨opened⟩, ∀l∈list⟨token⟩, follows Products l ⇒
    read_from (placed p q t Times[a] false e) s l ≡ read_from (placed p q t No_factor false Product[{ left = a, right = e }]) s l = fun p q t a e s l _ {
  let b : before = { parts = p, sides = q, terms = t, factors = No_factor, negative = false }; let o : expression = Product[{ left = a, right = e }];
  let u = factor_of b o; let v = term_of b o; let z = side_of b o; let w = whole_of b o;
  case l { [] → case s { [] → qed | _ :: _ → qed } | x :: l →
    case x {
      Digits[_] → qed | Name[_] → qed | Quoted[_] → qed | Hat → qed | Open → qed
      Close → case s { [] → qed | o :: _ → case o { Group[_] → qed | Function[_] → qed } }
      Plus → qed | Minus → qed | Star → qed | Slash → qed | Comma → qed
      Equal → case q { No_side → qed | Equals[_] → qed } | End → case s { [] → qed | _ :: _ → qed }
      Left_brace → case s { [] → qed | _ :: _ → qed } | Right_brace → case s { [] → qed | _ :: _ → qed }
      Unknown → case s { [] → qed | _ :: _ → qed } } } }
val over_law : ∀p∈parts, ∀q∈sides, ∀t∈terms, ∀a e∈expression, ∀s∈list⟨opened⟩, ∀l∈list⟨token⟩, follows Products l ⇒
    read_from (placed p q t Over[a] false e) s l ≡ read_from (placed p q t No_factor false Quotient[{ left = a, right = e }]) s l = fun p q t a e s l _ {
  let b : before = { parts = p, sides = q, terms = t, factors = No_factor, negative = false }; let o : expression = Quotient[{ left = a, right = e }];
  let u = factor_of b o; let v = term_of b o; let z = side_of b o; let w = whole_of b o;
  case l { [] → case s { [] → qed | _ :: _ → qed } | x :: l →
    case x {
      Digits[_] → qed | Name[_] → qed | Quoted[_] → qed | Hat → qed | Open → qed
      Close → case s { [] → qed | o :: _ → case o { Group[_] → qed | Function[_] → qed } }
      Plus → qed | Minus → qed | Star → qed | Slash → qed | Comma → qed
      Equal → case q { No_side → qed | Equals[_] → qed } | End → case s { [] → qed | _ :: _ → qed }
      Left_brace → case s { [] → qed | _ :: _ → qed } | Right_brace → case s { [] → qed | _ :: _ → qed }
      Unknown → case s { [] → qed | _ :: _ → qed } } } }
val add_law : ∀p∈parts, ∀q∈sides, ∀a e∈expression, ∀s∈list⟨opened⟩, ∀l∈list⟨token⟩, follows Sums l ⇒
    read_from (placed p q Add_to[a] No_factor false e) s l ≡ read_from (placed p q No_term No_factor false Sum[{ left = a, right = e }]) s l = fun p q a e s l _ {
  let b : before = { parts = p, sides = q, terms = No_term, factors = No_factor, negative = false }; let o : expression = Sum[{ left = a, right = e }];
  let u = factor_of b o; let v = term_of b o; let z = side_of b o; let w = whole_of b o;
  case l { [] → case s { [] → qed | _ :: _ → qed } | x :: l →
    case x {
      Digits[_] → qed | Name[_] → qed | Quoted[_] → qed | Hat → qed | Open → qed
      Close → case s { [] → qed | o :: _ → case o { Group[_] → qed | Function[_] → qed } }
      Plus → qed | Minus → qed | Star → qed | Slash → qed | Comma → qed
      Equal → case q { No_side → qed | Equals[_] → qed } | End → case s { [] → qed | _ :: _ → qed }
      Left_brace → case s { [] → qed | _ :: _ → qed } | Right_brace → case s { [] → qed | _ :: _ → qed }
      Unknown → case s { [] → qed | _ :: _ → qed } } } }
val take_law : ∀p∈parts, ∀q∈sides, ∀a e∈expression, ∀s∈list⟨opened⟩, ∀l∈list⟨token⟩, follows Sums l ⇒
    read_from (placed p q Take_from[a] No_factor false e) s l ≡ read_from (placed p q No_term No_factor false Difference[{ left = a, right = e }]) s l = fun p q a e s l _ {
  let b : before = { parts = p, sides = q, terms = No_term, factors = No_factor, negative = false }; let o : expression = Difference[{ left = a, right = e }];
  let u = factor_of b o; let v = term_of b o; let z = side_of b o; let w = whole_of b o;
  case l { [] → case s { [] → qed | _ :: _ → qed } | x :: l →
    case x {
      Digits[_] → qed | Name[_] → qed | Quoted[_] → qed | Hat → qed | Open → qed
      Close → case s { [] → qed | o :: _ → case o { Group[_] → qed | Function[_] → qed } }
      Plus → qed | Minus → qed | Star → qed | Slash → qed | Comma → qed
      Equal → case q { No_side → qed | Equals[_] → qed } | End → case s { [] → qed | _ :: _ → qed }
      Left_brace → case s { [] → qed | _ :: _ → qed } | Right_brace → case s { [] → qed | _ :: _ → qed }
      Unknown → case s { [] → qed | _ :: _ → qed } } } }
val equals_law : ∀p∈parts, ∀a e∈expression, ∀s∈list⟨opened⟩, ∀l∈list⟨token⟩, follows Equations l ⇒
    read_from (placed p Equals[a] No_term No_factor false e) s l ≡ read_from (placed p No_side No_term No_factor false Equation[{ left = a, right = e }]) s l = fun p a e s l _ {
  let b : before = { parts = p, sides = No_side, terms = No_term, factors = No_factor, negative = false }; let o : expression = Equation[{ left = a, right = e }];
  let u = factor_of b o; let v = term_of b o; let z = side_of b o; let w = whole_of b o;
  case l { [] → case s { [] → qed | _ :: _ → qed } | x :: l →
    case x {
      Digits[_] → qed | Name[_] → qed | Quoted[_] → qed | Hat → qed | Open → qed
      Close → case s { [] → qed | o :: _ → case o { Group[_] → qed | Function[_] → qed } }
      Plus → qed | Minus → qed | Star → qed | Slash → qed | Comma → qed
      Equal → qed | End → case s { [] → qed | _ :: _ → qed }
      Left_brace → case s { [] → qed | _ :: _ → qed } | Right_brace → case s { [] → qed | _ :: _ → qed }
      Unknown → case s { [] → qed | _ :: _ → qed } } } }
val then_law : ∀a e∈expression, ∀s∈list⟨opened⟩, ∀l∈list⟨token⟩, follows Lists l ⇒
    read_from (placed Then[a] No_side No_term No_factor false e) s l ≡ read_from (placed No_part No_side No_term No_factor false Several[{ left = a, right = e }]) s l = fun a e s l _ {
  case l { [] → case s { [] → qed | _ :: _ → qed } | x :: l →
    case x {
      Digits[_] → qed | Name[_] → qed | Quoted[_] → qed | Hat → qed | Open → qed
      Close → case s { [] → qed | o :: _ → case o { Group[_] → qed | Function[_] → qed } }
      Plus → qed | Minus → qed | Star → qed | Slash → qed | Comma → qed
      Equal → qed | End → case s { [] → qed | _ :: _ → qed }
      Left_brace → case s { [] → qed | _ :: _ → qed } | Right_brace → case s { [] → qed | _ :: _ → qed }
      Unknown → case s { [] → qed | _ :: _ → qed } } } }
// A name that is not before a parenthesis is a variable.
val name_law : ∀b∈before, ∀n∈chars, ∀s∈list⟨opened⟩, ∀l∈list⟨token⟩, not_open l ⇒
    read_from Named[{ before = b, name = n }] s l ≡ read_from After[{ before = b, value = Variable[n] }] s l = fun b n s l _ {
  let u = factor_of b Variable[n]; let v = term_of b Variable[n]; let z = side_of b Variable[n]; let w = whole_of b Variable[n];
  case l { [] → case s { [] → qed | _ :: _ → qed } | x :: l →
    case x {
      Digits[_] → case s { [] → qed | _ :: _ → qed } | Name[_] → case s { [] → qed | _ :: _ → qed }
      Quoted[_] → case s { [] → qed | _ :: _ → qed } | Hat → qed | Open → qed
      Close → case s { [] → qed | o :: _ → case o { Group[_] → qed | Function[_] → qed } }
      Plus → qed | Minus → qed | Star → qed | Slash → qed | Comma → qed
      Equal → case b.sides { No_side → qed | Equals[_] → qed } | End → case s { [] → qed | _ :: _ → qed }
      Left_brace → case s { [] → qed | _ :: _ → qed } | Right_brace → case s { [] → qed | _ :: _ → qed }
      Unknown → case s { [] → qed | _ :: _ → qed } } } }

//// The theorem /////////////////////////////////////////////////////////////

// What can be before an expression that is written at the level [n].
val no_part : parts ⇒ bool = fun p { case p { No_part → true | _ → false } }
val no_side : sides ⇒ bool = fun q { case q { No_side → true | _ → false } }
val no_term : terms ⇒ bool = fun t { case t { No_term → true | _ → false } }
val no_factor : factors ⇒ bool = fun f { case f { No_factor → true | _ → false } }
val fits : level ⇒ parts ⇒ sides ⇒ terms ⇒ factors ⇒ bool ⇒ bool = fun n p q t f b {
  case n {
    Lists → no_part p && no_side q && no_term t && no_factor f && not b | Equations → no_side q && no_term t && no_factor f && not b
    Sums → no_term t && no_factor f && not b | Products → no_factor f && not b
    Signs → not b | Powers → true | Atoms → true } }
// What can be after it.
val ends : level ⇒ list⟨token⟩ ⇒ bool = fun n l { case n { Powers → not_open l | Atoms → not_open l | _ → follows n l } }

// An expression that holds together more can be followed by more tokens.
val ends_weaker : ∀m n∈level, ∀l∈list⟨token⟩, ¬ lower n m ⇒ ends m l ⇒ ends n l = fun m n l _ _ {
  case l { [] → case n { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed } | x :: _ →
    case x {
      Digits[_] → case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed
        Powers → case n { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
        Atoms → case n { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed } }
      Name[_] → case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed
        Powers → case n { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
        Atoms → case n { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed } }
      Quoted[_] → case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed
        Powers → case n { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
        Atoms → case n { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed } }
      Plus → case n {
        Lists → case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
        Equations → case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
        Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
      Minus → case n {
        Lists → case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
        Equations → case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
        Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
      Star → case n {
        Lists → case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
        Equations → case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
        Sums → case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
        Products → qed | Signs → qed | Powers → qed | Atoms → qed }
      Slash → case n {
        Lists → case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
        Equations → case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
        Sums → case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
        Products → qed | Signs → qed | Powers → qed | Atoms → qed }
      Hat → case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed
        Powers → case n { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
        Atoms → case n { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed } }
      Comma → case n { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
      Open → case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed
        Powers → case n { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
        Atoms → case n { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed } }
      Close → case n { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
      Equal → case n {
        Lists → case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
        Equations → case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
        Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
      End → case n { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
      Left_brace → case n { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
      Right_brace → case n { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
      Unknown → case n { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed } } } }
val lower_same : ∀m∈level, ¬ lower m m = fun m { case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed } }
val fits_nothing : ∀m∈level, fits m No_part No_side No_term No_factor false = fun m { case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed } }
val ends_close : ∀m∈level, ∀l∈list⟨token⟩, ends m (Close :: l) = fun m l { case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed } }
val fits_more : ∀m n∈level, ∀p∈parts, ∀q∈sides, ∀t∈terms, ∀f∈factors, ∀b∈bool, ¬ lower m n ⇒ fits n p q t f b ⇒ fits m p q t f b = fun m n p q t f b _ _ {
  let x = no_part p; let w = no_side q; let y = no_term t; let z = no_factor f;
  case n {
    Powers → case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed } | Atoms → case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed }
    Signs     → if b { qed } else { case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed } }
    Products  → if z { if b { qed } else { case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed } } } else { qed }
    Sums      → if y { if z { if b { qed } else { case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed } } } else { qed } } else { qed }
    Equations → if w { if y { if z { if b { qed } else { case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed } } } else { qed } } else { qed } } else { qed }
    Lists     → if x { if w { if y { if z { if b { qed } else { case m { Lists → qed | Equations → qed | Sums → qed | Products → qed | Signs → qed | Powers → qed | Atoms → qed } } } else { qed } } else { qed } } else { qed } } else { qed } } }

val rec write_law : ∀e∈expression, ∀n∈level, ∀p∈parts, ∀q∈sides, ∀t∈terms, ∀f∈factors, ∀b∈bool, ∀s∈list⟨opened⟩, ∀l∈list⟨token⟩,
    fits n p q t f b ⇒ ends n l ⇒ read_from (waiting p q t f b) s (write n e l) ≡ read_from (placed p q t f b e) s l = fun e n p q t f b s l _ _ {
  // the same when there are no parentheses
  let inside : ∀p∈parts, ∀q∈sides, ∀t∈terms, ∀f∈factors, ∀b∈bool, ∀s∈list⟨opened⟩, ∀l∈list⟨token⟩, fits (level_of e) p q t f b ⇒ ends (level_of e) l ⇒
      read_from (waiting p q t f b) s (write (level_of e) e l) ≡ read_from (placed p q t f b e) s l = fun p q t f b s l _ _ {
    case e {
      Number[_] → qed | Text[_] → qed
      Variable[x] → use name_law { parts = p, sides = q, terms = t, factors = f, negative = b } x s l {}; qed
      Power[x]  → let y : token = Digits[x.exponent]; use write_law x.base Atoms p q t f b s (Hat :: y :: l) {} {}; qed
      Opposite[a] → if b { qed } else { let m = write Powers a l; use ends_weaker Signs Powers l {} {}; use write_law a Powers p q t f true s l {} {}; use sign_law p q t f a s l {}; qed }
      Call[x] →
        let c : before = { parts = p, sides = q, terms = t, factors = f, negative = b }; let g : opened = Function[{ before = c, name = x.name }];
        let m = write Lists x.argument (Close :: l); use write_law x.argument Lists No_part No_side No_term No_factor false (g :: s) (Close :: l) {} {}; qed
      Several[x] → case p { No_part → case q { No_side → case t { No_term → case f { No_factor → if b { qed } else {
          let m = write Equations x.right l; use write_law x.left Lists p q t f b s (Comma :: m) {} {};
          use ends_weaker Lists Equations l {} {}; use write_law x.right Equations Then[x.left] No_side No_term No_factor false s l {} {};
          use then_law x.left x.right s l {}; qed } | Times[_] → qed | Over[_] → qed } | Add_to[_] → qed | Take_from[_] → qed } | Equals[_] → qed } | Then[_] → qed }
      Equation[x] → case q { No_side → case t { No_term → case f { No_factor → if b { qed } else {
          let m = write Sums x.right l; use write_law x.left Sums p q t f b s (Equal :: m) {} {};
          use ends_weaker Equations Sums l {} {}; use write_law x.right Sums p Equals[x.left] No_term No_factor false s l {} {};
          use equals_law p x.left x.right s l {}; qed } | Times[_] → qed | Over[_] → qed } | Add_to[_] → qed | Take_from[_] → qed } | Equals[_] → qed }
      Sum[x] → case t { No_term → case f { No_factor → if b { qed } else { 
          let m = write Products x.right l; use write_law x.left Sums p q t f b s (Plus :: m) {} {};
          use ends_weaker Sums Products l {} {}; use write_law x.right Products p q Add_to[x.left] No_factor false s l {} {};
          use add_law p q x.left x.right s l {}; qed } | Times[_] → qed | Over[_] → qed } | Add_to[_] → qed | Take_from[_] → qed }
      Difference[x] → case t { No_term → case f { No_factor → if b { qed } else { 
          let m = write Products x.right l; use write_law x.left Sums p q t f b s (Minus :: m) {} {};
          use ends_weaker Sums Products l {} {}; use write_law x.right Products p q Take_from[x.left] No_factor false s l {} {};
          use take_law p q x.left x.right s l {}; qed } | Times[_] → qed | Over[_] → qed } | Add_to[_] → qed | Take_from[_] → qed }
      Product[x] → case f { No_factor → if b { qed } else { 
          let m = write Signs x.right l; use write_law x.left Products p q t f b s (Star :: m) {} {};
          use ends_weaker Products Signs l {} {}; use write_law x.right Signs p q t Times[x.left] false s l {} {};
          use times_law p q t x.left x.right s l {}; qed } | Times[_] → qed | Over[_] → qed }
      Quotient[x] → case f { No_factor → if b { qed } else { 
          let m = write Signs x.right l; use write_law x.left Products p q t f b s (Slash :: m) {} {};
          use ends_weaker Products Signs l {} {}; use write_law x.right Signs p q t Over[x.left] false s l {} {};
          use over_law p q t x.left x.right s l {}; qed } | Times[_] → qed | Over[_] → qed }
    } };
  let m = level_of e;
  if lower m n {
    let c : before = { parts = p, sides = q, terms = t, factors = f, negative = b }; let k = write m e (Close :: l);
    use lower_same m; use fits_nothing m; use ends_close m l; use inside No_part No_side No_term No_factor false (Group[c] :: s) (Close :: l) {} {}; qed
  } else { use lower_same m; use fits_more m n p q t f b {} {}; use ends_weaker n m l {} {}; use inside p q t f b s l {} {}; qed } }
// A whole expression, when the next token is not in an expression.
val read_law : ∀e∈expression, ∀l∈list⟨token⟩, follows Lists l ⇒ read_expression (write Lists e l) ≡ read_from After[{ before = nothing_before, value = e }] [] l =
  fun e l _ { use write_law e Lists No_part No_side No_term No_factor false [] l {} {}; qed }

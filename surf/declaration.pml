// A declaration of a scene: a word that says what it is, and an expression, for example
//   surface s = x^2 + y^2 - 1, color = (0.9, 0.6, 0.2), legend = "one sheet";
// The program keeps the text and the meaning, and their type says that they correspond.
include lib.bool
include lib.list
include lib.uint8
include lib.string
include lib.chars
include surf.expression
include surf.expression_proof
include surf.words

type meaning = { kind : chars ; body : expression }
type understood = [ Not_understood ; Understood of meaning ]
val meaning_of_tokens : list⟨token⟩ ⇒ understood = fun l {
  case l { [] → Not_understood | t :: l →
    case t {
      Name[k] →
        case read_expression l {
          Wrong   → Not_understood
          Read[r] → case r.rest { [] → Not_understood | u :: m → case m { _ :: _ → Not_understood | [] →
            case u { End → Understood[{ kind = k, body = r.value }] | _ → Not_understood } } } }
      _ → Not_understood } } }
val meaning_of : chars ⇒ understood = fun t { meaning_of_tokens (tokens_of t) }

val tokens_for : meaning ⇒ list⟨token⟩ = fun m { Name[m.kind] :: write Lists m.body (End :: []) }
val text_for : meaning ⇒ chars = fun m { spell (tokens_for m) }

//// The text that is written has the same meaning ///////////////////////////

// The names and the numbers of an expression can be written.
val rec is_writable : expression ⇒ bool = fun e {
  case e {
    Number[a] → is_correct Digits[a] | Variable[a] → is_correct Name[a] | Text[a] → is_correct Quoted[a]
    Call[c] → is_correct Name[c.name] && is_writable c.argument
    Several[r] → is_writable r.left && is_writable r.right | Equation[r] → is_writable r.left && is_writable r.right
    Sum[r] → is_writable r.left && is_writable r.right | Difference[r] → is_writable r.left && is_writable r.right
    Product[r] → is_writable r.left && is_writable r.right | Quotient[r] → is_writable r.left && is_writable r.right
    Opposite[a] → is_writable a | Power[r] → is_writable r.base && is_correct Digits[r.exponent] } }
val can_write : meaning ⇒ bool = fun m { is_correct Name[m.kind] && is_writable m.body }

val rec writable_law : ∀e∈expression, ∀n∈level, ∀l∈list⟨token⟩, is_writable e ⇒ all_correct l ⇒ all_correct (write n e l) = fun e n l _ _ {
  let inside : ∀l∈list⟨token⟩, all_correct l ⇒ all_correct (write (level_of e) e l) = fun l _ {
    case e {
      Number[_] → qed | Variable[_] → qed | Text[_] → qed
      Call[c] → if is_correct Name[c.name] { let m = write Lists c.argument (Close :: l); use writable_law c.argument Lists (Close :: l) {} {}; qed } else { qed }
      Opposite[a] → let m = write Powers a l; use writable_law a Powers l {} {}; qed
      Power[r] → if is_writable r.base { if is_correct Digits[r.exponent] { let x : token = Digits[r.exponent];
        use writable_law r.base Atoms (Hat :: x :: l) {} {}; qed } else { qed } } else { qed }
      Several[r] → if is_writable r.left { let m = write Equations r.right l; use writable_law r.right Equations l {} {};
        use writable_law r.left Lists (Comma :: m) {} {}; qed } else { qed }
      Equation[r] → if is_writable r.left { let m = write Sums r.right l; use writable_law r.right Sums l {} {};
        use writable_law r.left Sums (Equal :: m) {} {}; qed } else { qed }
      Sum[r] → if is_writable r.left { let m = write Products r.right l; use writable_law r.right Products l {} {};
        use writable_law r.left Sums (Plus :: m) {} {}; qed } else { qed }
      Difference[r] → if is_writable r.left { let m = write Products r.right l; use writable_law r.right Products l {} {};
        use writable_law r.left Sums (Minus :: m) {} {}; qed } else { qed }
      Product[r] → if is_writable r.left { let m = write Signs r.right l; use writable_law r.right Signs l {} {};
        use writable_law r.left Products (Star :: m) {} {}; qed } else { qed }
      Quotient[r] → if is_writable r.left { let m = write Signs r.right l; use writable_law r.right Signs l {} {};
        use writable_law r.left Products (Slash :: m) {} {}; qed } else { qed } } };
  let m = level_of e; use lower_same m;
  if lower m n { let k = write m e (Close :: l); use inside (Close :: l) {}; qed } else { use inside l {}; qed } }

val text_law : ∀m∈meaning, can_write m ⇒ meaning_of (text_for m) ≡ Understood[m] = fun m _ {
  if is_correct Name[m.kind] {
    let l = write Lists m.body (End :: []); use writable_law m.body Lists (End :: []) {} {}; use spell_law (Name[m.kind] :: l) {};
    use read_law m.body (End :: []) {}; let t = text_for m;
    show tokens_of t ≡ Name[m.kind] :: l; show read_expression l ≡ Read[{ value = m.body, rest = End :: [] }]; qed
  } else { qed } }

//// Declarations ////////////////////////////////////////////////////////////

// The text is the one of the user, or the one that the program writes.
type declaration = ∃t m, { text : t∈chars ; meaning : m∈(meaning | meaning_of t ≡ Understood[m]) }
val written : ∀m∈meaning, can_write m ⇒ declaration = fun m _ { use text_law m {}; { text = text_for m, meaning = m } }

// The same after a text without tokens, which is kept: the comments and the spaces of the user.
val written_after : ∀p∈chars, ∀m∈meaning, is_silent p ⇒ can_write m ⇒ declaration = fun p m _ _ {
  let t = text_for m; use text_law m {}; use silent_law p t {}; { text = app p t, meaning = m } }

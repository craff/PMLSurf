// The tokens of a text, and the text of some tokens: it is proved that it gives the same tokens again.
include lib.bool
include lib.list
include lib.list_proofs
include lib.uint8
include lib.uint64
include lib.string
include lib.chars
include surf.expression

//// Characters //////////////////////////////////////////////////////////////

val in_digits : char ⇒ bool = fun c { is_digit c || c =?₈ '.' }
val is_first : char ⇒ bool = fun c { char_between 'a' 'z' c || char_between 'A' 'Z' c }
val in_name : char ⇒ bool = fun c { is_first c || is_digit c || c =?₈ '_' }

//// Reading /////////////////////////////////////////////////////////////////

// The word that is being read, with its first characters.
type word = [ Nothing ; In_digits of chars ; In_name of chars ; In_quotes of chars ; In_comment ]
type found = { tokens : list⟨token⟩ ; word : word }
val one_token : token ⇒ found = fun t { { tokens = t :: [], word = Nothing } }
val in_word : word ⇒ found = fun w { { tokens = [], word = w } }
// What a character begins.
val start : char ⇒ found = fun c {
  if in_digits c { in_word In_digits[c :: []] } else { if is_first c { in_word In_name[c :: []] } else { if is_blank c { in_word Nothing } else {
  if c =?₈ '"' { in_word In_quotes[[]] } else { if c =?₈ '#' { in_word In_comment } else {
  one_token (
    if c =?₈ '+' { Plus } else { if c =?₈ '-' { Minus } else { if c =?₈ '*' { Star } else { if c =?₈ '/' { Slash } else { if c =?₈ '^' { Hat } else {
    if c =?₈ ',' { Comma } else { if c =?₈ '(' { Open } else { if c =?₈ ')' { Close } else { if c =?₈ '=' { Equal } else { if c =?₈ ';' { End } else {
    if c =?₈ '{' { Left_brace } else { if c =?₈ '}' { Right_brace } else { Unknown } } } } } } } } } } } }) } } } } } }
// The word [t] is finished before [c].
val before_it : token ⇒ char ⇒ found = fun t c { let r = start c; { tokens = t :: r.tokens, word = r.word } }
val next_char : word ⇒ char ⇒ found = fun w c {
  case w {
    Nothing      → start c
    In_digits[a] → if in_digits c { in_word In_digits[app a (c :: [])] } else { before_it Digits[a] c }
    In_name[a]   → if in_name c { in_word In_name[app a (c :: [])] } else { before_it Name[a] c }
    In_quotes[a] → if c =?₈ '"' { one_token Quoted[a] } else { in_word In_quotes[app a (c :: [])] }
    In_comment   → if c =?₈ '\n' { in_word Nothing } else { in_word In_comment } } }
val last_token : word ⇒ list⟨token⟩ = fun w {
  case w { Nothing → [] | In_comment → [] | In_digits[a] → Digits[a] :: [] | In_name[a] → Name[a] :: [] | In_quotes[_] → Unknown :: [] } }
val rec tokens_from : word ⇒ chars ⇒ list⟨token⟩ = fun w l {
  case l { [] → last_token w | c :: l → let r = next_char w c; app r.tokens (tokens_from r.word l) } }
val tokens_of : chars ⇒ list⟨token⟩ = fun l { tokens_from Nothing l }

//// Writing /////////////////////////////////////////////////////////////////

val spaced : char ⇒ chars = fun c { ' ' :: c :: ' ' :: [] }
// Is a minus after this token a difference?
val ends_value : token ⇒ bool = fun t { case t { Digits[_] → true | Name[_] → true | Quoted[_] → true | Close → true | _ → false } }
// [value] says if the token before ends a value.
val spell_token : bool ⇒ token ⇒ chars = fun value t {
  case t {
    Digits[a] → a | Name[a] → a | Quoted[a] → '"' :: app a ('"' :: []) | Plus → spaced '+' | Minus → if value { spaced '-' } else { '-' :: [] } | Star → spaced '*' | Slash → spaced '/'
    Hat → '^' :: [] | Comma → ',' :: ' ' :: [] | Open → '(' :: [] | Close → ')' :: [] | Equal → spaced '=' | End → ';' :: []
    Left_brace → spaced '{' | Right_brace → spaced '}' | Unknown → '?' :: [] } }
val is_word : token ⇒ bool = fun t { case t { Digits[_] → true | Name[_] → true | _ → false } }
val begins_word : list⟨token⟩ ⇒ bool = fun l { case l { [] → false | t :: _ → is_word t } }
// Two words that follow each other need a space.
val rec spell_after : bool ⇒ list⟨token⟩ ⇒ chars = fun value l {
  case l { [] → [] | t :: l →
    let m = spell_after (ends_value t) l; app (spell_token value t) (if is_word t && begins_word l { ' ' :: m } else { m }) } }
val spell : list⟨token⟩ ⇒ chars = spell_after false

//// The proof ///////////////////////////////////////////////////////////////

val rec all_chars : (char ⇒ bool) ⇒ chars ⇒ bool = fun f l { case l { [] → true | c :: l → f c && all_chars f l } }
val not_quote : char ⇒ bool = fun c { not (c =?₈ '"') }
// The tokens that a text can have.
val is_correct : token ⇒ bool = fun t {
  case t {
    Digits[a] → case a { [] → false | c :: l → in_digits c && all_chars in_digits l }
    Name[a]   → case a { [] → false | c :: l → not (in_digits c) && is_first c && all_chars in_name l }
    Quoted[a] → all_chars not_quote a
    Unknown   → false
    _         → true } }
val rec all_correct : list⟨token⟩ ⇒ bool = fun l { case l { [] → true | t :: l → is_correct t && all_correct l } }

val rec digits_law : ∀a d l∈chars, all_chars in_digits d ⇒ tokens_from In_digits[a] (app d l) ≡ tokens_from In_digits[app a d] l = fun a d l _ {
  case d { [] → use app_nil a; qed | c :: e → if in_digits c {
    let b = app a (c :: []); use app_asso a (c :: []) e; let m = app e l; let u = tokens_from In_digits[b] m; use digits_law b e l {}; qed } else { ✂ } } }
val rec name_chars_law : ∀a d l∈chars, all_chars in_name d ⇒ tokens_from In_name[a] (app d l) ≡ tokens_from In_name[app a d] l = fun a d l _ {
  case d { [] → use app_nil a; qed | c :: e → if in_name c {
    let b = app a (c :: []); use app_asso a (c :: []) e; let m = app e l; let u = tokens_from In_name[b] m; use name_chars_law b e l {}; qed } else { ✂ } } }
val rec quotes_law : ∀a d l∈chars, all_chars not_quote d ⇒ tokens_from In_quotes[a] (app d l) ≡ tokens_from In_quotes[app a d] l = fun a d l _ {
  case d { [] → use app_nil a; qed | c :: e → if c =?₈ '"' { ✂ } else {
    let b = app a (c :: []); use app_asso a (c :: []) e; let m = app e l; let u = tokens_from In_quotes[b] m; use quotes_law b e l {}; qed } } }

// A text that does not continue a word.
val quiet : chars ⇒ bool = fun l { case l { [] → true | c :: _ → not (in_digits c) && not (in_name c) } }
val digits_end : ∀a l∈chars, quiet l ⇒ tokens_from In_digits[a] l ≡ Digits[a] :: tokens_from Nothing l = fun a l _ {
  case l { [] → qed | c :: k → if in_digits c { ✂ } else { let r = start c; let u = tokens_from r.word k; let v = app r.tokens u; qed } } }
val name_end : ∀a l∈chars, quiet l ⇒ tokens_from In_name[a] l ≡ Name[a] :: tokens_from Nothing l = fun a l _ {
  case l { [] → qed | c :: k → if in_name c { if in_digits c { ✂ } else { ✂ } } else { let r = start c; let u = tokens_from r.word k; let v = app r.tokens u; qed } } }
// What is after a token in a text.
val rest_of : token ⇒ list⟨token⟩ ⇒ chars = fun t l { let m = spell_after (ends_value t) l; if is_word t && begins_word l { ' ' :: m } else { m } }
val quiet_law : ∀t∈token, ∀l∈list⟨token⟩, is_word t ⇒ quiet (rest_of t l) = fun t l _ {
  case l { [] → qed | u :: k →
    let value = ends_value t; let m = rest_of u k;
    case u {
      Digits[_] → let n = spell_after value l; qed | Name[_] → let n = spell_after value l; qed
      Quoted[a] → let n = app a ('"' :: []); let n = app n m; qed
      Plus → qed | Minus → if value { qed } else { qed } | Star → qed | Slash → qed | Hat → qed | Comma → qed | Open → qed | Close → qed | Equal → qed | End → qed
      Left_brace → qed | Right_brace → qed | Unknown → qed } } }

// The text of some tokens gives the same tokens again.
val rec spell_after_law : ∀value∈bool, ∀l∈list⟨token⟩, all_correct l ⇒ tokens_of (spell_after value l) ≡ l = fun value l _ {
  case l { [] → qed | t :: k →
    let ends = ends_value t; use spell_after_law ends k {}; let m = rest_of t k; let n = spell_after ends k; let u = tokens_from Nothing n;
    let same : tokens_from Nothing m ≡ k = if is_word t { if begins_word k { qed } else { qed } } else { qed };
    case t {
      Digits[a] → case a { [] → ✂ | c :: d →
        if in_digits c { use quiet_law t k {}; use digits_law (c :: []) d m {}; use digits_end a m {}; let x = app d m; qed } else { ✂ } }
      Name[a]   → case a { [] → ✂ | c :: d →
        if in_digits c { ✂ } else { if is_first c { use quiet_law t k {}; use name_chars_law (c :: []) d m {}; use name_end a m {}; let x = app d m; qed } else { ✂ } } }
      Quoted[a] →
        let x = '"' :: m; use quotes_law [] a x {}; use app_asso a ('"' :: []) m; let y = app a x; qed
      Plus → qed | Minus → if value { qed } else { qed } | Star → qed | Slash → qed | Hat → qed | Comma → qed | Open → qed | Close → qed | Equal → qed | End → qed
      Left_brace → qed | Right_brace → qed | Unknown → ✂ } } }
val spell_law : ∀l∈list⟨token⟩, all_correct l ⇒ tokens_of (spell l) ≡ l = fun l _ { spell_after_law false l {} }

//// What is before the first token //////////////////////////////////////////

// Is there no token in [p], and is its last word finished? [w] is the word before it.
val rec is_silent_from : word ⇒ chars ⇒ bool = fun w p {
  case p {
    []     → case w { Nothing → true | _ → false }
    c :: p → let r = next_char w c; case r.tokens { [] → is_silent_from r.word p | _ :: _ → false } } }
val is_silent : chars ⇒ bool = is_silent_from Nothing
val rec silent_from_law : ∀w∈word, ∀p l∈chars, is_silent_from w p ⇒ tokens_from w (app p l) ≡ tokens_from Nothing l = fun w p l _ {
  case p {
    []     → case w { Nothing → qed | In_digits[_] → ✂ | In_name[_] → ✂ | In_quotes[_] → ✂ | In_comment → ✂ }
    c :: q → let r = next_char w c; let m = app q l;
      case r.tokens { [] → use silent_from_law r.word q l {}; let u = tokens_from r.word m; qed | _ :: _ → ✂ } } }
// The comments before a declaration do not change its tokens.
val silent_law : ∀p l∈chars, is_silent p ⇒ tokens_of (app p l) ≡ tokens_of l = fun p l _ { silent_from_law Nothing p l {} }

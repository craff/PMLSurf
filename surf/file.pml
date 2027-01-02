// A file is cut in declarations, and the texts one after the other are the file again, with its comments and its spaces.
include lib.bool
include lib.list
include lib.list_proofs
include lib.uint8
include lib.string
include lib.chars
include surf.expression
include surf.words
include surf.declaration

// Where a character is: a semicolon ends a declaration, but not in quotes or in a comment.
type spot = [ Plain ; Quotes ; Comment ]
val next_spot : spot ⇒ char ⇒ spot = fun s c {
  case s {
    Plain   → if c =?₈ '"' { Quotes } else { if c =?₈ '#' { Comment } else { Plain } }
    Quotes  → if c =?₈ '"' { Plain } else { Quotes }
    Comment → if c =?₈ '\n' { Plain } else { Comment } } }
val is_plain : spot ⇒ bool = fun s { case s { Plain → true | _ → false } }
// [a] is the beginning of the present text.
val rec cut_from : spot ⇒ chars ⇒ chars ⇒ list⟨chars⟩ = fun s a l {
  case l { [] → a :: [] | c :: l →
    let b = app a (c :: []); if is_plain s && c =?₈ ';' { b :: cut_from Plain [] l } else { cut_from (next_spot s c) b l } } }
val cut : chars ⇒ list⟨chars⟩ = fun l { cut_from Plain [] l }
val rec joined : list⟨chars⟩ ⇒ chars = fun l { case l { [] → [] | t :: l → app t (joined l) } }

val rec cut_from_law : ∀s∈spot, ∀a l∈chars, joined (cut_from s a l) ≡ app a l = fun s a l {
  case l { [] → use app_nil a; qed | c :: k →
    let b = app a (c :: []); use app_asso a (c :: []) k;
    if is_plain s { if c =?₈ ';' { use cut_from_law Plain [] k; let r = cut_from Plain [] k; qed } else { let t = next_spot s c; use cut_from_law t b k; qed } }
    else { let t = next_spot s c; use cut_from_law t b k; qed } } }
val cut_law : ∀l∈chars, joined (cut l) ≡ l = fun l { use cut_from_law Plain [] l; qed }

//// Documents ///////////////////////////////////////////////////////////////

// A text that is not a declaration yet is kept: a comment at the end of the file, or what the user is writing.
type item = [ Good of declaration ; Other of chars ]
type document = list⟨item⟩
val item_of : chars ⇒ item = fun t {
  let m = meaning_of t; case m { Not_understood → Other[t] | Understood[m] → Good[{ text = t, meaning = m }] } }
val text_of_item : item ⇒ chars = fun i { case i { Good[d] → d.text | Other[t] → t } }
val open_text : chars ⇒ document = fun l { map item_of (cut l) }
val text_of : document ⇒ chars = fun d { joined (map text_of_item d) }

val item_law : ∀t∈chars, text_of_item (item_of t) ≡ t = fun t { let m = meaning_of t; case m { Not_understood → qed | Understood[_] → qed } }
val rec items_law : ∀l∈list⟨chars⟩, map text_of_item (map item_of l) ≡ l = fun l {
  case l { [] → qed | t :: k → use item_law t; use items_law k; let i = item_of t; let r = map item_of k; qed } }
// A file that is opened and written again does not change.
val file_law : ∀l∈chars, text_of (open_text l) ≡ l = fun l { let c = cut l; use items_law c; use cut_law l; let r = map item_of c; qed }

// The name [app] is the one of a type where there are windows.
val put_before : ∀a, list⟨a⟩ ⇒ list⟨a⟩ ⇒ list⟨a⟩ = fun a b { app a b }

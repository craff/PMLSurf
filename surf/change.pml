// The changes that the interface makes in a declaration without its text: the new text is written by the program, with the same comments before.
include lib.bool
include lib.option
include lib.list
include lib.uint8
include lib.uint64
include lib.uint64_proofs
include lib.float64
include lib.string
include lib.chars
include surf.expression
include surf.term
include surf.figures
include surf.words
include surf.declaration
include surf.file

//// Properties //////////////////////////////////////////////////////////////

val pair_of : expression ⇒ expression ⇒ expression = fun a b { Several[{ left = a, right = b }] }
val several_of : expression ⇒ list⟨expression⟩ ⇒ expression = fun e l { fold_left pair_of e l }
// The property [n] has the value [v]: it is changed, or added at the end.
val rec set_in : list⟨expression⟩ ⇒ chars ⇒ expression ⇒ list⟨expression⟩ = fun l n v {
  let new : expression = Equation[{ left = Variable[n], right = v }];
  case l { [] → new :: [] | e :: l →
    let here : bool = case e { Equation[r] → case r.left { Variable[m] → same_chars m n | _ → false } | _ → false };
    if here { new :: l } else { e :: set_in l n v } } }
// The first part is the value of the declaration, and not a property.
val set_property : expression ⇒ chars ⇒ expression ⇒ expression = fun e n v {
  case parts_of e [] { [] → e | f :: l → several_of f (set_in l n v) } }

// A number from 0 to 1, in hundredths.
val hundredths : uint64 ⇒ expression = fun n {
  Number[to_chars (if 100u64 ≤ n { "1" } else { concat ((if n < 10u64 { "0.0" } else { "0." }) :: decimal n :: []) })] }
val whole_expression : uint64 ⇒ expression = fun n { Number[to_chars (decimal n)] }
// A number of halves, for the sizes in pixels.
val halves : uint64 ⇒ expression = fun n { Number[to_chars (concat (decimal (n / 2u64) :: (if n % 2u64 =? 1u64 { ".5" } else { "" }) :: []))] }
val color_expression : uint64 ⇒ uint64 ⇒ uint64 ⇒ expression = fun r g b {
  Several[{ left = Several[{ left = hundredths r, right = hundredths g }], right = hundredths b }] }

//// Declarations ////////////////////////////////////////////////////////////

// The comments and the spaces before the first token of a text.
val rec before_tokens : word ⇒ chars ⇒ chars ⇒ chars ⇒ chars = fun w last now l {
  case l { [] → last | c :: l →
    let r = next_char w c; let now = app now (c :: []);
    case r.tokens { _ :: _ → last | [] →
      case r.word { Nothing → before_tokens Nothing now now l | In_comment → before_tokens In_comment last now l | _ → last } } } }
// The meaning [m] instead of the one of [d], if it can be written.
val changed : declaration ⇒ meaning ⇒ declaration = fun d m {
  let p = before_tokens Nothing [] [] d.text;
  if is_silent p { if can_write m { written_after p m {} {} } else { d } } else { d } }

//// The parts of a declaration //////////////////////////////////////////////

// The first part has the name "": it is a name, = and the value.
type part_text = { name : chars ; text : str }
type edit = [ Set of { name : chars ; value : expression } ; Remove of chars ; Part of part_text ]
val no_name : chars = []
val expression_text : expression ⇒ str = fun e { case e { Text[t] → of_chars t | _ → of_chars (spell (write Lists e [])) } }
val read_text : str ⇒ option⟨expression⟩ = fun s {
  case read_expression (put_before (tokens_of (to_chars s)) (End :: [])) {
    Wrong   → None
    Read[r] → case r.rest { [] → None | t :: l → case t { End → if no_more l { Some[r.value] } else { None } | _ → None } } } }
val rec remove_in : list⟨expression⟩ ⇒ chars ⇒ list⟨expression⟩ = fun l n {
  case l { [] → [] | e :: l →
    let here : bool = case e { Equation[r] → case r.left { Variable[m] → same_chars m n | _ → false } | _ → false }; if here { l } else { e :: remove_in l n } } }
val remove_property : expression ⇒ chars ⇒ expression = fun e n { case parts_of e [] { [] → e | f :: l → several_of f (remove_in l n) } }
val set_first : expression ⇒ expression ⇒ expression = fun e v { case parts_of e [] { [] → v | _ :: l → several_of v l } }
val with_body : declaration ⇒ expression ⇒ declaration = fun d e { changed d { kind = d.meaning.kind, body = e } }
// The declaration after a change, or nothing if the text cannot be read.
val edited : declaration ⇒ edit ⇒ option⟨declaration⟩ = fun d e {
  let b = d.meaning.body;
  case e {
    Set[p]    → Some[with_body d (set_property b p.name p.value)]
    Remove[n] → Some[with_body d (remove_property b n)]
    Part[p]   →
      if is_str p.name "legend" { Some[with_body d (set_property b p.name Text[to_chars p.text])] } else {
        case read_text p.text { None → None | Some[v] → Some[with_body d (if no_more p.name { set_first b v } else { set_property b p.name v })] } } } }

// What each kind of declaration can have.
val names_for : chars ⇒ list⟨str⟩ = fun k {
  let times = "from" :: "until" :: [];
  if is_str k "surface" { "color" :: "back" :: "opacity" :: "bound" :: times } else { if is_str k "curve" { "on" :: "color" :: "width" :: times } else {
  if is_str k "point" { "color" :: "size" :: "legend" :: times } else { if is_str k "segment" { "color" :: "size" :: times } else { [] } } } } }
// The value of a new property. [surfaces] are the names of the surfaces.
val first_value : str ⇒ list⟨str⟩ ⇒ expression = fun n surfaces {
  if str_equal n "color" || str_equal n "back" { color_expression 90u64 60u64 20u64 } else { if str_equal n "opacity" { hundredths 50u64 } else {
  if str_equal n "bound" { Variable[to_chars "z"] } else { if str_equal n "legend" { Text[to_chars "text"] } else {
  if str_equal n "on" { Variable[to_chars (case surfaces { [] → "s" | x :: _ → x })] } else { if str_equal n "from" || str_equal n "until" { whole_expression 1u64 } else { Number[to_chars "5"] } } } } } } }
val rec surface_names : document ⇒ list⟨str⟩ = fun l {
  case l { [] → [] | i :: l →
    let rest = surface_names l;
    case i { Other[_] → rest | Good[d] →
      if is_str d.meaning.kind "surface" { case parts_of d.meaning.body [] { [] → rest | e :: _ → case e { Equation[r] → expression_text r.left :: rest | _ → rest } } } else { rest } } } }

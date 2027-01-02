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
val colored_as : declaration ⇒ chars ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ declaration = fun d n r g b {
  changed d { kind = d.meaning.kind, body = set_property d.meaning.body n (color_expression r g b) } }
// The size of a point or of a segment, and the width of a curve, in pixels, or the opacity of a surface, in hundredths: the other declarations
// have none of them.
val size_name : chars ⇒ option⟨str⟩ = fun k {
  if is_str k "curve" { Some["width"] } else { if is_str k "point" || is_str k "segment" { Some["size"] } else { if is_str k "surface" { Some["opacity"] } else { None } } } }
val sized_as : declaration ⇒ uint64 ⇒ declaration = fun d n {
  case size_name d.meaning.kind { None → d | Some[s] →
    changed d { kind = d.meaning.kind, body = set_property d.meaning.body (to_chars s) (if is_str d.meaning.kind "surface" { hundredths n } else { Number[to_chars (decimal n)] }) } } }
// The greatest value of its slider.
val greatest_size : chars ⇒ uint64 = fun k { if is_str k "surface" { 100u64 } else { 30u64 } }
val size_of_declaration : list⟨definition⟩ ⇒ float64 ⇒ declaration ⇒ uint64 = fun l time d {
  let usual = if is_str d.meaning.kind "curve" { 3u64 } else { if is_str d.meaning.kind "point" { 10u64 } else { if is_str d.meaning.kind "surface" { 100u64 } else { 4u64 } } };
  case size_name d.meaning.kind { None → 0u64 | Some[s] → case declared_of d.meaning.body { Bad[_] → usual | Fine[r] →
    case property_named r.properties s { None → usual | Some[e] →
      case one_term l e { Bad[_] → usual | Fine[t] →
        let x = value_at (at_time time) t *ᶠ (if is_str d.meaning.kind "surface" { 100f64 } else { 1f64 }) +ᶠ 0.5f64;
        if 0f64 ≤ᶠ x { if x ≤ᶠ 1000f64 { f64_to_u64 x } else { 1000u64 } } else { 0u64 } } } } } }
// Only the surfaces, the curves, the points and the segments have a color.
val has_color : chars ⇒ bool = fun k { is_str k "surface" || is_str k "curve" || is_str k "point" || is_str k "segment" }

// The color of a declaration, from 0 to 100, at this time. It is white if it is not written.
type percents = { red : uint64 ; green : uint64 ; blue : uint64 }
val percent : float64 ⇒ term ⇒ uint64 = fun time t {
  let x = value_at (at_time time) t *ᶠ 100f64 +ᶠ 0.5f64; if 0f64 ≤ᶠ x { if x ≤ᶠ 100f64 { f64_to_u64 x } else { 100u64 } } else { 0u64 } }
val color_of_declaration : list⟨definition⟩ ⇒ float64 ⇒ declaration ⇒ percents = fun l time d {
  let white : percents = { red = 100u64, green = 100u64, blue = 100u64 };
  case declared_of d.meaning.body { Bad[_] → white | Fine[r] →
    case property_named r.properties "color" { None → white | Some[e] →
      case three_terms l e { Bad[_] → white | Fine[p] → { red = percent time p.x, green = percent time p.y, blue = percent time p.z } } } } }

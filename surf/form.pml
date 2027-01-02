// The form for the declaration that is chosen: a row for each property, with the object that fits its value. Only the expressions are texts.
include lib.bool
include lib.option
include lib.list
include lib.uint8
include lib.uint64
include lib.uint64_proofs
include lib.float64
include lib.string
include lib.chars
include lib.text
include lib.drawing
include lib.control
include lib.scroll
include lib.edit
include lib.field
include lib.menu
include lib.form
include surf.expression
include surf.words
include surf.term
include surf.figures
include surf.declaration
include surf.file
include surf.change

//// Rows ////////////////////////////////////////////////////////////////////

// A row remembers what each kind of object needs: only one of them is used.
type row_state = { text : writing ; color : color_sliders ; size : gripped ; remove : held }
val new_row : row_state = { text = (field 1u64 "" (fun _ { {} })).start, color = (color_picker 100u64 { red = 0u64, green = 0u64, blue = 0u64 } (fun _ { {} })).start
                          , size = { gripped = false }, remove = not_held }
val row_name : ∀m, str ⇒ control⟨{},m⟩ = fun s { let c = label s; { start = c.start, writes = c.writes, width = fun _ _ { rigid 66u64 }, height = c.height, draw = c.draw, react = c.react } }
type simple_row⟨s⟩ = both⟨{},both⟨s,held⟩⟩
val row_with : ∀s m, str ⇒ control⟨s,m⟩ ⇒ m ⇒ control⟨simple_row⟨s⟩,m⟩ = fun name c gone { beside (row_name name) (beside c (button "×" gone)) }
val row_of_state : ∀s, s ⇒ held ⇒ simple_row⟨s⟩ = fun x h { { one = {}, two = { one = x, two = h } } }
val text_row : ∀m, str ⇒ str ⇒ (str ⇒ m) ⇒ m ⇒ control⟨row_state,m⟩ = fun name s send gone {
  inside_state (fun (x:row_state) { row_of_state x.text x.remove }) (fun r (x:row_state) { { text = r.two.one, color = x.color, size = x.size, remove = r.two.two } }) new_row
    (row_with name (field 40u64 s send) gone) }
val color_row : ∀m, str ⇒ color ⇒ (color ⇒ m) ⇒ m ⇒ control⟨row_state,m⟩ = fun name c send gone {
  inside_state (fun (x:row_state) { row_of_state x.color x.remove }) (fun r (x:row_state) { { text = x.text, color = r.two.one, size = x.size, remove = r.two.two } }) new_row
    (row_with name (color_picker 100u64 c send) gone) }
val size_row : ∀m, str ⇒ uint64 ⇒ uint64 ⇒ (uint64 ⇒ m) ⇒ m ⇒ control⟨row_state,m⟩ = fun name most n send gone {
  inside_state (fun (x:row_state) { row_of_state x.size x.remove }) (fun r (x:row_state) { { text = x.text, color = x.color, size = r.two.one, remove = r.two.two } }) new_row
    (row_with name (slider most n send) gone) }
// One of some names. There is no button to remove it if [gone] is not given.
val names_row : ∀m, str ⇒ list⟨str⟩ ⇒ uint64 ⇒ (uint64 ⇒ m) ⇒ control⟨row_state,m⟩ = fun name l chosen send {
  inside_state (fun (_:row_state) { { one = {}, two = {} } }) (fun _ (x:row_state) { x }) new_row (beside (row_name name) (tab_bar l chosen send)) }
// The first row cannot be removed.
val first_row : ∀m, str ⇒ str ⇒ (str ⇒ m) ⇒ control⟨row_state,m⟩ = fun name s send {
  inside_state (fun (x:row_state) { { one = {}, two = x.text } }) (fun r (x:row_state) { { text = r.two, color = x.color, size = x.size, remove = x.remove } }) new_row
    (beside (row_name name) (field 40u64 s send)) }

//// The form ////////////////////////////////////////////////////////////////

// A value that is a number, or three ones, in hundredths: the other ones depend on a definition or on the time, and they are texts.
val constant_part : expression ⇒ option⟨uint64⟩ = fun e {
  case e { Number[a] → case one_term [] e { Bad[_] → None | Fine[t] →
      let x = value_at (at_time 0f64) t *ᶠ 100f64 +ᶠ 0.5f64; if 0f64 ≤ᶠ x { if x ≤ᶠ 10000f64 { Some[f64_to_u64 x] } else { None } } else { None } } | _ → None } }
val constant_color : expression ⇒ option⟨color⟩ = fun e {
  case parts_of e [] { [] → None | a :: l → case l { [] → None | b :: l → case l { [] → None | c :: l →
    if not (no_more l) { None } else {
      case constant_part a { None → None | Some[r] → case constant_part b { None → None | Some[g] → case constant_part c { None → None | Some[b] →
        if r ≤ 100u64 && g ≤ 100u64 && b ≤ 100u64 { Some[{ red = r, green = g, blue = b }] } else { None } } } } } } } } }
val rec place_in : list⟨str⟩ ⇒ str ⇒ uint64 ⇒ uint64 = fun l s i { case l { [] → 1000u64 | x :: l → if str_equal x s { i } else { place_in l s (i + 1u64) } } }
val rec nth_name : list⟨str⟩ ⇒ uint64 ⇒ str = fun l i { case l { [] → "" | x :: l → if i =? 0u64 { x } else { nth_name l (i - 1u64) } } }

// The text that the user is writing in the part [name], even if it cannot be read yet.
type draft = { part : chars ; text : str ; good : bool }
val text_of_part : option⟨draft⟩ ⇒ chars ⇒ str ⇒ str = fun o n s { case o { None → s | Some[d] → if same_chars d.part n { d.text } else { s } } }

val property_row : ∀m, option⟨draft⟩ ⇒ list⟨str⟩ ⇒ property ⇒ (edit ⇒ m) ⇒ control⟨row_state,m⟩ = fun o surfaces p send {
  let m such that send : edit ⇒ m; let n = p.name; let name = of_chars n; let e = p.value; let gone = send Remove[n]; let set = fun v { send Set[{ name = n, value = v }] };
  let text : {} ⇒ control⟨row_state,m⟩ = fun _ { text_row name (text_of_part o n (expression_text e)) (fun s { send Part[{ name = n, text = s }] }) gone };
  if str_equal name "color" || str_equal name "back" {
    case constant_color e { None → text {} | Some[c] → color_row name c (fun (c:color) { set (color_expression c.red c.green c.blue) }) gone } } else {
  if str_equal name "opacity" {
    case constant_part e { None → text {} | Some[k] → if k ≤ 100u64 { size_row name 100u64 k (fun k { set (hundredths k) }) gone } else { text {} } } } else {
  if str_equal name "size" || str_equal name "width" {
    case constant_part e { None → text {} | Some[k] → if k ≤ 3000u64 { size_row name 60u64 ((k + 25u64) / 50u64) (fun k { set (halves k) }) gone } else { text {} } } } else {
  if str_equal name "from" || str_equal name "until" {
    case constant_part e { None → text {} | Some[k] → let k = k / 100u64; if 1u64 ≤ k && k ≤ 20u64 {
      size_row (concat (name :: " " :: decimal k :: [])) 19u64 (k - 1u64) (fun k { set (whole_expression (k + 1u64)) }) gone } else { text {} } } } else {
  if str_equal name "on" { names_row name surfaces (place_in surfaces (expression_text e) 0u64) (fun i { set Variable[to_chars (nth_name surfaces i)] }) }
  else { text {} } } } } } }
val rec property_rows : ∀m, option⟨draft⟩ ⇒ list⟨str⟩ ⇒ list⟨property⟩ ⇒ (edit ⇒ m) ⇒ list⟨control⟨row_state,m⟩⟩ ⇒ list⟨control⟨row_state,m⟩⟩ = fun o surfaces l send rest {
  case l { [] → rest | p :: l → property_row o surfaces p send :: property_rows o surfaces l send rest } }
val rec missing : list⟨str⟩ ⇒ list⟨property⟩ ⇒ list⟨str⟩ = fun l m {
  case l { [] → [] | n :: l → let rest = missing l m; case property_named m n { None → n :: rest | Some[_] → rest } } }
val form_rows : ∀m, option⟨draft⟩ ⇒ list⟨str⟩ ⇒ declaration ⇒ (edit ⇒ m) ⇒ list⟨control⟨row_state,m⟩⟩ = fun o surfaces d send {
  let m such that send : edit ⇒ m; let body = d.meaning.body;
  let first : control⟨row_state,m⟩ =
    first_row (of_chars d.meaning.kind) (text_of_part o no_name (case parts_of body [] { [] → "" | e :: _ → expression_text e })) (fun s { send Part[{ name = no_name, text = s }] });
  let l : list⟨property⟩ = case declared_of body { Bad[_] → [] | Fine[r] → r.properties };
  let others = missing (names_for d.meaning.kind) l;
  let last : list⟨control⟨row_state,m⟩⟩ = case others { [] → [] | _ :: _ →
    names_row "add" others 1000u64 (fun i { let n = nth_name others i; send Set[{ name = to_chars n, value = first_value n surfaces }] }) :: [] };
  first :: property_rows o surfaces l send last }

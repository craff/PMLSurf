// PMLSurf: a scene, its declarations and its time. The scene is turned with the mouse, and a declaration is changed in the field.
include lib.bool
include lib.option
include lib.list
include lib.uint8
include lib.uint64
include lib.uint64_proofs
include lib.int64
include lib.float32
include lib.float64
include lib.string
include lib.string_print
include lib.chars
include lib.error
include lib.file
include lib.environment
include lib.shader
include lib.picture
include lib.scene
include lib.event
include lib.drawing
include lib.control
include lib.scroll
include lib.rows
include lib.field
include lib.dialog
include lib.edit
include lib.editor
include lib.menu
include lib.split
include lib.file_dialog
include lib.app
include surf.expression
include surf.term
include surf.surface
include surf.figures
include surf.declaration
include surf.file
include surf.paint
include surf.change

type vector = { x : float32 ; y : float32 ; z : float32 }
val dot : vector ⇒ vector ⇒ float32 = fun u v { u.x *ᶠ₃₂ v.x +ᶠ₃₂ u.y *ᶠ₃₂ v.y +ᶠ₃₂ u.z *ᶠ₃₂ v.z }
// u + k v
val plus : vector ⇒ float32 ⇒ vector ⇒ vector = fun u k v { { x = u.x +ᶠ₃₂ k *ᶠ₃₂ v.x, y = u.y +ᶠ₃₂ k *ᶠ₃₂ v.y, z = u.z +ᶠ₃₂ k *ᶠ₃₂ v.z } }
val unit : vector ⇒ vector = fun u { let k = 1f32 /ᶠ₃₂ f32_sqrt (dot u u); { x = k *ᶠ₃₂ u.x, y = k *ᶠ₃₂ u.y, z = k *ᶠ₃₂ u.z } }
val cross : vector ⇒ vector ⇒ vector = fun u v {
  { x = u.y *ᶠ₃₂ v.z -ᶠ₃₂ u.z *ᶠ₃₂ v.y, y = u.z *ᶠ₃₂ v.x -ᶠ₃₂ u.x *ᶠ₃₂ v.z, z = u.x *ᶠ₃₂ v.y -ᶠ₃₂ u.y *ᶠ₃₂ v.x } }
// The object follows the mouse: a small turn, and the three directions are made orthogonal again.
val turn : view⟨float32⟩ ⇒ uint64 ⇒ uint64 ⇒ view⟨float32⟩ = fun v right down {
  let a = { x = v.a1, y = v.a2, z = v.a3 }; let b = { x = v.b1, y = v.b2, z = v.b3 }; let c = { x = v.c1, y = v.c2, z = v.c3 };
  let pixels = fun n { 0.01f32 *ᶠ₃₂ f32_of_i64 (i64_of_u64 n) };
  let c = unit (plus (plus c (0f32 -ᶠ₃₂ pixels right) a) (pixels down) b); let a = unit (plus a (0f32 -ᶠ₃₂ dot a c) c); let b = cross c a;
  { a1 = a.x, a2 = a.y, a3 = a.z, b1 = b.x, b2 = b.y, b3 = b.z, c1 = c.x, c2 = c.y, c3 = c.z, far = v.far, wide = v.wide, tall = v.tall } }


// What is being asked to the user, or to the system.
type work = [ No_work ; Choose_read ; Choose_write ; Overwrite ; Leaving ; Gone ; Reading of str ; Writing of str ]
// The scene is always the one of the texts. The time goes from 0 to 2π, and starts again.
type state = { items : document ; scene : scene_state ; chosen : uint64 ; view : view⟨float32⟩ ; time : float64 ; paused : bool ; speed : float64 ; smooth : bool ; saved : bool ; page : uint64
             ; browser : browser ; work : work ; report : str }
type message = [ Write of str ; Choose of uint64 ; Turn of { right : uint64 ; down : uint64 } ; Stop ; Nearer ; Farther ; Tick of uint64 ; Go of uint64 ; Pause
               ; Slower ; Faster ; Color of percents ; Thick of uint64 ; Open ; Save ; Browse of browse ; Was_read of str ; Was_written ; Failed ; Answer of bool ; Smooth ; Leave ; Stay ; Quit ; Page of uint64 ; Write_all of str ]

//// Declarations ////////////////////////////////////////////////////////////

// A text is the lines before the last one and its first spaces, which the field does not show, and the rest of this line.
type two_parts = { before : chars ; line : chars }
val rec last_line : chars ⇒ chars ⇒ chars ⇒ two_parts = fun before a l {
  case l { [] → { before = before, line = a } | c :: l →
    let b = put_before a (c :: []); let blank = c =?₈ '\n' || c =?₈ ' ' && no_more a; if blank { last_line (put_before before b) [] l } else { last_line before b l } } }
val line_of_item : item ⇒ str = fun i { of_chars (last_line [] [] (text_of_item i)).line }
val rec nth_item : document ⇒ uint64 ⇒ item = fun d i { case d { [] → Other[[]] | x :: d → if i =? 0u64 { x } else { nth_item d (i - 1u64) } } }
// The text of the declaration number [i] is changed, and its meaning is read again. The other ones stay as they are.
val rec change_item : document ⇒ uint64 ⇒ str ⇒ document = fun d i s {
  case d { [] → [] | x :: d →
    if i =? 0u64 { let p = last_line [] [] (text_of_item x); item_of (put_before p.before (to_chars s)) :: d } else { x :: change_item d (i - 1u64) s } } }

// The declaration number [i] has this color. Its text is written again, and the other texts stay as they are.
val rec color_item : document ⇒ uint64 ⇒ percents ⇒ document = fun d i c {
  case d { [] → [] | x :: d →
    if i =? 0u64 { case x { Other[_] → x :: d | Good[r] → Good[colored_as r (to_chars "color") c.red c.green c.blue] :: d } }
    else { x :: color_item d (i - 1u64) c } } }
val rec size_item : document ⇒ uint64 ⇒ uint64 ⇒ document = fun d i n {
  case d { [] → [] | x :: d →
    if i =? 0u64 { case x { Other[_] → x :: d | Good[r] → Good[sized_as r n] :: d } } else { x :: size_item d (i - 1u64) n } } }

//// What each message does //////////////////////////////////////////////////

val with_view : state ⇒ view⟨float32⟩ ⇒ state = fun s v {
  { items = s.items, scene = s.scene, chosen = s.chosen, view = v, time = s.time, paused = s.paused, speed = s.speed, smooth = s.smooth, saved = s.saved, page = s.page, browser = s.browser, work = s.work, report = s.report } }
val with_time : state ⇒ float64 ⇒ bool ⇒ float64 ⇒ state = fun s t paused speed {
  { items = s.items, scene = s.scene, chosen = s.chosen, view = s.view, time = t, paused = paused, speed = speed, smooth = s.smooth, saved = s.saved, page = s.page, browser = s.browser, work = s.work, report = s.report } }
val resize : view⟨float32⟩ ⇒ float32 ⇒ view⟨float32⟩ = fun v k { { (v : view⟨float32⟩) with far = v.far *ᶠ₃₂ k } }
val in_turn : float64 ⇒ float64 = fun x { if x <ᶠ 6.283185307179586f64 { x } else { x -ᶠ 6.283185307179586f64 } }
// The texts are changed, and they are in a file only if [saved].
val with_items : state ⇒ document ⇒ bool ⇒ state = fun s d saved {
  { items = d, scene = scene_from empty_scene d, chosen = s.chosen, view = s.view, time = s.time, paused = s.paused, speed = s.speed, smooth = s.smooth, saved = saved, page = s.page, browser = s.browser, work = s.work, report = "" } }
val with_work : state ⇒ browser ⇒ work ⇒ str ⇒ state = fun s b w r {
  { items = s.items, scene = s.scene, chosen = s.chosen, view = s.view, time = s.time, paused = s.paused, speed = s.speed, smooth = s.smooth, saved = s.saved, page = s.page, browser = b, work = w, report = r } }
// Is there already a file with this name? We only know the names of the directory that is shown.
val rec is_name : list⟨str⟩ ⇒ str ⇒ bool = fun l n { case l { [] → false | s :: l → str_equal s n || is_name l n } }
val may_exist : browser ⇒ bool = fun b { is_absolute b.file || is_name b.names b.file }
// Closed: otherwise the checker unfolds all that it uses in the record of the program, and needs 5 GB. A proof about it can open it.
val close step : message ⇒ state ⇒ state = fun m s {
  case m {
    Write[t]  → with_items s (change_item s.items s.chosen t) false
    Color[c]  → with_items s (color_item s.items s.chosen c) false
    Thick[n]  → with_items s (size_item s.items s.chosen n) false
    Choose[i] → { items = s.items, scene = s.scene, chosen = i, view = s.view, time = s.time, paused = s.paused, speed = s.speed, smooth = s.smooth, saved = s.saved, page = s.page, browser = s.browser, work = s.work, report = s.report }
    Turn[r]   → with_view s (turn s.view r.right r.down)
    Stop      → s
    Nearer    → with_view s (resize s.view 0.8f32)
    Farther   → with_view s (resize s.view 1.25f32)
    Tick[n]   → with_time s (in_turn (s.time +ᶠ s.speed *ᶠ f64_of_u64 n *ᶠ 0.001f64)) s.paused s.speed
    Go[n]     → with_time s (f64_of_u64 n *ᶠ 0.01f64) s.paused s.speed
    Pause     → with_time s s.time (not s.paused) s.speed
    Slower    → with_time s s.time s.paused (s.speed *ᶠ 0.7f64)
    Faster    → with_time s s.time s.paused (s.speed *ᶠ 1.4f64)
    Open      → with_work s (new_browser s.browser.directory s.browser.file) Choose_read ""
    Save      → with_work s (new_browser s.browser.directory s.browser.file) Choose_write ""
    Was_read[t] → let s = with_items s (open_text (to_chars t)) true; with_work s s.browser No_work "The file is read."
    Was_written → with_work (with_items s s.items true) s.browser No_work "The file is written."
    Failed    → with_work s s.browser No_work "The system refuses this file."
    Smooth    → { items = s.items, scene = s.scene, chosen = s.chosen, view = s.view, time = s.time, paused = s.paused, speed = s.speed
                , smooth = not s.smooth, saved = s.saved, page = s.page, browser = s.browser, work = s.work, report = s.report }
    Write_all[t] → with_items s (open_text (to_chars t)) false
    Page[n]   → { items = s.items, scene = s.scene, chosen = s.chosen, view = s.view, time = s.time, paused = s.paused, speed = s.speed
                , smooth = s.smooth, saved = s.saved, page = n, browser = s.browser, work = s.work, report = s.report }
    Leave     → with_work s s.browser Leaving ""
    Stay      → with_work s s.browser No_work ""
    Quit      → with_work s s.browser Gone ""
    Answer[b] → with_work s s.browser (if b { Writing[path_of s.browser] } else { Choose_write }) ""
    Browse[b] →
      case b {
        Cancel → with_work s s.browser No_work ""
        Accept → case s.work { Choose_read → with_work s s.browser Reading[path_of s.browser] "" | Choose_write → with_work s s.browser (if may_exist s.browser { Overwrite } else { Writing[path_of s.browser] }) "" | _ → s }
        _      → with_work s (browse_step b s.browser) s.work "" } } }

// A file always receives all the texts, one after the other: [file_law] says that it is read again as the same scene.
val perform : state ⇒ꜝ list⟨message⟩ = fun s {
  case s.work {
    Reading[p] → try fail { let t = read_file p fail; Was_read[t] :: [] } with _ { Failed :: [] }
    Writing[p] → try fail { write_file p (of_chars (text_of s.items)) fail; Was_written :: [] } with _ { Failed :: [] }
    No_work    → []
    Overwrite  → []
    Leaving    → []
    Gone       → []
    _          → if s.browser.to_read { Browse[Names[read_names s.browser.directory]] :: [] } else { [] } } }
val is_wanted : state ⇒ bool = fun s {
  case s.work { Reading[_] → true | Writing[_] → true | No_work → false | Overwrite → false | Leaving → false | Gone → false | _ → s.browser.to_read } }
val is_asking : state ⇒ bool = fun s { case s.work { Overwrite → true | Leaving → true | _ → false } }
val is_gone : state ⇒ bool = fun s { case s.work { Gone → true | _ → false } }
// Closing the window only asks a question if the scene is not in a file.
val close_messages : state ⇒ list⟨message⟩ = fun s { if s.saved { [] } else { Leave :: [] } }
val is_choosing : state ⇒ bool = fun s { case s.work { Choose_read → true | Choose_write → true | Overwrite → true | _ → false } }

//// The window //////////////////////////////////////////////////////////////

// The texts of the scene are written over the picture.
val on_screen : view⟨float32⟩ ⇒ box ⇒ vector ⇒ place = fun v b p {
  let eye = eye_distance *ᶠ₃₂ v.far; let away = (eye -ᶠ₃₂ (v.c1 *ᶠ₃₂ p.x +ᶠ₃₂ v.c2 *ᶠ₃₂ p.y +ᶠ₃₂ v.c3 *ᶠ₃₂ p.z)) /ᶠ₃₂ eye;
  let x = (v.a1 *ᶠ₃₂ p.x +ᶠ₃₂ v.a2 *ᶠ₃₂ p.y +ᶠ₃₂ v.a3 *ᶠ₃₂ p.z) /ᶠ₃₂ (away *ᶠ₃₂ v.far *ᶠ₃₂ v.wide); let y = (v.b1 *ᶠ₃₂ p.x +ᶠ₃₂ v.b2 *ᶠ₃₂ p.y +ᶠ₃₂ v.b3 *ᶠ₃₂ p.z) /ᶠ₃₂ (away *ᶠ₃₂ v.far);
  let at : float32 ⇒ uint64 ⇒ uint64 = fun x n { f32_to_u64 ((clamp (0.5f32 *ᶠ₃₂ (x +ᶠ₃₂ 1f32))) *ᶠ₃₂ f32_of_u64 n) };
  { x = b.left + at x b.width, y = b.top + at (0f32 -ᶠ₃₂ y) b.height } }
val rec draw_labels : theme ⇒ view⟨float32⟩ ⇒ float64 ⇒ box ⇒ box ⇒ list⟨text_label⟩ ⇒ list⟨drawing⟩ = fun t v time b clip l {
  case l { [] → [] | k :: l →
    let f = fun x { f32_of_f64 (value_at (at_time time) x) }; let p = on_screen v b { x = f k.x, y = f k.y, z = f k.z };
    drawn (common clip b) Text[{ left = p.x + 7u64, top = p.y - 22u64, face = t.bold, text = of_chars k.text, color = t.ink }] :: draw_labels t v time b clip l } }
val labelled : ∀s m, (theme ⇒ box ⇒ box ⇒ list⟨drawing⟩) ⇒ control⟨s,m⟩ ⇒ control⟨s,m⟩ = fun f c {
  { start = c.start, writes = c.writes, width = c.width, height = c.height, react = c.react, draw = fun t b clip s { put_before (c.draw t b clip s) (f t b clip) } } }

val view_for : state ⇒ uint64 ⇒ uint64 ⇒ view⟨float32⟩ = fun s w h {
  { (s.view : view⟨float32⟩) with wide = if h =? 0u64 { 1f32 } else { f32_of_u64 w /ᶠ₃₂ f32_of_u64 h }, tall = if h =? 0u64 { 1f32 } else { f32_of_u64 h } } }
val turn_message : uint64 ⇒ uint64 ⇒ message = fun x y { Turn[{ right = x, down = y }] }
val stop : message = Stop
val write_message : str ⇒ message = fun s { Write[s] }
val choose_message : uint64 ⇒ message = fun n { Choose[n] }
val go_message : uint64 ⇒ message = fun n { Go[n] }
val small_button : str ⇒ message ⇒ control⟨held,message⟩ = fun s m { button s m }
val mistakes_of : state ⇒ str = fun s {
  case s.scene.mistakes { [] → s.report | m :: _ → concat (m.reason :: " " :: of_chars m.name :: []) } }
// The parts of the window: the type of each one says what it remembers.
val picture_part : state ⇒ control⟨both⟨grip,{}⟩,message⟩ = fun s {
  labelled (fun t (b:box) clip { draw_labels t (view_for s b.width b.height) s.time b clip s.scene.labels })
    (draggable turn_message stop (canvas_for { grain = 4u64, smooth = s.smooth } 300u64 240u64 (fun w h { objects_of (view_for s w h) s.time s.scene.figures }))) }
type three_buttons = both⟨held,both⟨held,held⟩⟩
val three_of : control⟨held,message⟩ ⇒ control⟨held,message⟩ ⇒ control⟨held,message⟩ ⇒ control⟨three_buttons,message⟩ = fun a b c { beside a (beside b c) }
type time_state = both⟨three_buttons,both⟨gripped,three_buttons⟩⟩
val time_part : state ⇒ control⟨time_state,message⟩ = fun s {
  let size = three_of (small_button "+" Nearer) (small_button "–" Farther) (small_button (if s.smooth { "Smooth" } else { "Fast" }) Smooth);
  beside (three_of (small_button (if s.paused { "Play" } else { "Pause" }) Pause) (small_button "Slower" Slower) (small_button "Faster" Faster))
    (beside (slider 628u64 (f64_to_u64 (s.time *ᶠ 100f64)) go_message) size) }
// Two pages: the declarations, one of which is changed, or the whole text. [file_law] says that this text is the one that the user writes.
type text_state = both⟨{},both⟨both⟨both⟨both⟨rail,listing⟩,writing⟩,editing⟩,{}⟩⟩
val page_message : uint64 ⇒ message = fun n { Page[n] }
val write_all : str ⇒ message = fun t { Write_all[t] }
val scene_colors : str ⇒ list⟨span⟩ =
  colors_of { comment = "#", keywords = "let" :: "surface" :: "curve" :: "point" :: "segment" :: "axes" :: "time" :: [] }
val close one_by_one : state ⇒ control⟨both⟨both⟨rail,listing⟩,writing⟩,message⟩ = fun s {
  above (scrolled_rows 110u64 (list_box (map line_of_item s.items) s.chosen choose_message)) (field 60u64 (line_of_item (nth_item s.items s.chosen)) write_message) }
val close whole_text : state ⇒ control⟨editing,message⟩ = fun s { editor 7u64 scene_colors (of_chars (text_of s.items)) write_all }
val text_part : state ⇒ control⟨text_state,message⟩ = fun s {
  above (tab_bar ("Declarations" :: "Text" :: []) s.page page_message) (above (either (s.page =? 0u64) (one_by_one s) (whole_text s)) (label (mistakes_of s))) }
// The color of the declaration that is chosen.
type color_state = both⟨gripped,both⟨gripped,gripped⟩⟩
val color_slider : uint64 ⇒ (uint64 ⇒ percents) ⇒ control⟨gripped,message⟩ = fun n f { slider 100u64 n (fun k { Color[f k] }) }
val color_part : state ⇒ control⟨color_state,message⟩ = fun s {
  let c : percents =
    case nth_item s.items s.chosen { Other[_] → { red = 0u64, green = 0u64, blue = 0u64 } | Good[d] → color_of_declaration s.scene.definitions s.time d };
  beside (color_slider c.red (fun k { { red = k, green = c.green, blue = c.blue } }))
    (beside (color_slider c.green (fun k { { red = c.red, green = k, blue = c.blue } })) (color_slider c.blue (fun k { { red = c.red, green = c.green, blue = k } }))) }
// The size, or the opacity of a surface. It is 0 for what has none.
val thick_message : uint64 ⇒ message = fun n { Thick[n] }
val size_slider : state ⇒ control⟨gripped,message⟩ = fun s {
  let n : uint64 = case nth_item s.items s.chosen { Other[_] → 0u64 | Good[d] → size_of_declaration s.scene.definitions s.time d };
  let most = case nth_item s.items s.chosen { Other[_] → 30u64 | Good[d] → greatest_size d.meaning.kind }; slider most n thick_message }
type file_state = both⟨held,both⟨held,both⟨color_state,gripped⟩⟩⟩
val file_part : state ⇒ control⟨file_state,message⟩ = fun s { beside (small_button "Open" Open) (beside (small_button "Write" Save) (beside (color_part s) (size_slider s))) }
type scene_part = split_state⟨both⟨grip,{}⟩,both⟨time_state,both⟨file_state,text_state⟩⟩⟩
type window_state = both⟨both⟨scene_part,browser_state⟩,asked⟩
// These two are closed for the same reason as [step].
val close scene_window : state ⇒ control⟨scene_part,message⟩ = fun s {
  margin 10u64 (split_above (picture_part s) (above (time_part s) (above (file_part s) (text_part s)))) }
val browse_message : browse ⇒ message = fun b { Browse[b] }
val close overwrite : control⟨asked,message⟩ =
  question "This file exists. Do you want to replace it?" { yes = "Replace", on_yes = Answer[true], no = "Cancel", on_no = Answer[false] }
val close leave : control⟨asked,message⟩ =
  question "The scene is not in a file. Do you want to quit?" { yes = "Quit", on_yes = Quit, no = "Stay", on_no = Stay }
val asked_of : state ⇒ control⟨asked,message⟩ = fun s { case s.work { Leaving → leave | _ → overwrite } }
val window_of : state ⇒ control⟨window_state,message⟩ = fun s {
  with_dialog (is_asking s) (asked_of s) (with_dialog (is_choosing s) (file_dialog (case s.work { Choose_read → "Open" | _ → "Write" }) s.browser browse_message) (scene_window s)) }

val program_of : str ⇒ str ⇒ app⟨state,message⟩ = fun name text {
  let d = open_text (to_chars text);
  let front : view⟨float32⟩ = { a1 = 1f32, a2 = 0f32, a3 = 0f32, b1 = 0f32, b2 = 1f32, b3 = 0f32, c1 = 0f32, c2 = 0f32, c3 = 1f32, far = 2f32, wide = 1f32, tall = 480f32 };
  { start = { items = d, scene = scene_from empty_scene d, chosen = 0u64, view = turn (turn front 40u64 0u64) 0u64 30u64, time = 0f64, paused = false, speed = 1f64
            , smooth = true, saved = true, page = 0u64, browser = browser_at name, work = No_work, report = "" }
  , step = step, ending = { finished = is_gone, asked = close_messages }, clock = { running = fun s { not s.paused }, tick = fun n { Tick[n] :: [] } }, effects = { wanted = is_wanted, perform = perform }
  , view = window_of } }

val first_text : str = "let a = 0.5 + 0.3 * sin(time);\nsurface s = x^2 + y^2 - z^2 - a;\ncurve c = z, on = s;\naxes l = 1.5;\n"
// The file is the value of the variable SCENE.
val main : {} =
  try fail {
    let name : str = case variable "SCENE" { None → "" | Some[n] → n };
    let text : str = if length name =? 0u64 { first_text } else { read_file name fail };
    run_app (program_of (if length name =? 0u64 { "scene.surf" } else { name }) text) "PMLSurf" 760u64 800u64 fail
  } with e { print_str (error_name e); print "\n" }

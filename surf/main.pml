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
include lib.trackball
include lib.file_dialog
include lib.app
include lib.arguments
include lib.text
include lib.float_string
include surf.expression
include surf.term
include surf.surface
include surf.figures
include surf.declaration
include surf.file
include surf.paint
include surf.change
include surf.form
include lib.form
include lib.vector32

// The directions of the view after a rotation.
val turn : view⟨float32⟩ ⇒ rotation ⇒ view⟨float32⟩ = fun v r {
  let f = turned r { right = xyz v.a1 v.a2 v.a3, up = xyz v.b1 v.b2 v.b3, near = xyz v.c1 v.c2 v.c3 }; let a = f.right; let b = f.up; let c = f.near;
  { a1 = a.x, a2 = a.y, a3 = a.z, b1 = b.x, b2 = b.y, b3 = b.z, c1 = c.x, c2 = c.y, c3 = c.z, far = v.far, wide = v.wide, tall = v.tall } }
// The front of the ball goes to the right and up.
val small_turn : float32 ⇒ float32 ⇒ rotation = fun x y { let eye = xyz 0f32 0f32 1f32; rotation_between eye (unit32 (xyz x y 1f32)) }

// What is being asked to the user, or to the system.
type work = [ No_work ; Choose_read ; Choose_write ; Overwrite ; Leaving ; Gone ; Reading of str ; Writing of str ]
// The scene is always the one of the texts. The time goes from 0 to 2π, and starts again.
type state = { items : document ; scene : painted_scene ; chosen : uint64 ; draft : option⟨draft⟩ ; view : view⟨float32⟩ ; time : float64 ; paused : bool ; speed : float64 ; smooth : bool ; saved : bool ; page : uint64
             ; browser : browser ; work : work ; report : str }
type message = [ Write of str ; Choose of uint64 ; Turn of rotation ; Stop ; Nearer ; Farther ; Tick of uint64 ; Go of uint64 ; Pause
               ; Slower ; Faster ; Edit of edit ; Open ; Save ; Browse of browse ; Was_read of str ; Was_written ; Failed ; Answer of bool ; Smooth ; Leave ; Stay ; Quit ; Page of uint64 ; Write_all of str ; Previous ; Next ]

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

val rec set_item : document ⇒ uint64 ⇒ declaration ⇒ document = fun l i d {
  case l { [] → [] | x :: l → if i =? 0u64 { Good[d] :: l } else { x :: set_item l (i - 1u64) d } } }

//// What each message does //////////////////////////////////////////////////

val with_view : state ⇒ view⟨float32⟩ ⇒ state = fun s v {
  { items = s.items, scene = s.scene, chosen = s.chosen, draft = s.draft, view = v, time = s.time, paused = s.paused, speed = s.speed, smooth = s.smooth, saved = s.saved, page = s.page, browser = s.browser, work = s.work, report = s.report } }
val with_time : state ⇒ float64 ⇒ bool ⇒ float64 ⇒ state = fun s t paused speed {
  { items = s.items, scene = s.scene, chosen = s.chosen, draft = s.draft, view = s.view, time = t, paused = paused, speed = speed, smooth = s.smooth, saved = s.saved, page = s.page, browser = s.browser, work = s.work, report = s.report } }
val resize : view⟨float32⟩ ⇒ float32 ⇒ view⟨float32⟩ = fun v k { { (v : view⟨float32⟩) with far = v.far *ᶠ₃₂ k } }
val in_turn : float64 ⇒ float64 = fun x { if x <ᶠ 6.283185307179586f64 { x } else { x -ᶠ 6.283185307179586f64 } }
// The texts are changed, and they are in a file only if [saved].
val with_items : state ⇒ document ⇒ bool ⇒ state = fun s d saved {
  { items = d, scene = scene_of d s.scene.step, chosen = s.chosen, draft = None, view = s.view, time = s.time, paused = s.paused, speed = s.speed, smooth = s.smooth, saved = saved, page = s.page, browser = s.browser, work = s.work, report = "" } }
val with_work : state ⇒ browser ⇒ work ⇒ str ⇒ state = fun s b w r {
  { items = s.items, scene = s.scene, chosen = s.chosen, draft = s.draft, view = s.view, time = s.time, paused = s.paused, speed = s.speed, smooth = s.smooth, saved = s.saved, page = s.page, browser = b, work = w, report = r } }
// Is there already a file with this name? We only know the names of the directory that is shown.
val rec is_name : list⟨str⟩ ⇒ str ⇒ bool = fun l n { case l { [] → false | s :: l → str_equal s n || is_name l n } }
val may_exist : browser ⇒ bool = fun b { is_absolute b.file || is_name b.names b.file }
// A change in the form. A text that cannot be read does not change the scene, and it stays in its field.
val with_draft : state ⇒ draft ⇒ state = fun s d { { (s : state) with draft = Some[d] } }
val edit_scene : state ⇒ edit ⇒ state = fun s e {
  case nth_item s.items s.chosen { Other[_] → s | Good[d] →
    case edited d e {
      None    → case e { Part[p] → with_draft s { part = p.name, text = p.text, good = false } | _ → s }
      Some[d] →
        let s = with_items s (set_item s.items s.chosen d) false;
        case e { Part[p] → with_draft s { part = p.name, text = p.text, good = true } | _ → s } } } }
// After a change, there may be less steps than before.
val shown_step : state ⇒ uint64 = fun s { if s.scene.step ≤ s.scene.steps { s.scene.step } else { s.scene.steps } }
val with_step : state ⇒ uint64 ⇒ state = fun s n { { (s : state) with scene = scene_of s.items n } }
// Closed: otherwise the checker unfolds all that it uses in the record of the program, and needs 5 GB. A proof about it can open it.
val close step : message ⇒ state ⇒ state = fun m s {
  case m {
    Write[t]  → with_items s (change_item s.items s.chosen t) false
    Edit[e]   → edit_scene s e
    Choose[i] → { items = s.items, scene = s.scene, chosen = i, draft = None, view = s.view, time = s.time, paused = s.paused, speed = s.speed, smooth = s.smooth, saved = s.saved, page = s.page, browser = s.browser, work = s.work, report = s.report }
    Turn[r]   → with_view s (turn s.view r)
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
    Was_read[t] → let first : painted_scene = { (s.scene : painted_scene) with step = 1u64 }; let s = with_items { (s : state) with scene = first } (open_text (to_chars t)) true; with_work s s.browser No_work "The file is read."
    Was_written → with_work (with_items s s.items true) s.browser No_work "The file is written."
    Failed    → with_work s s.browser No_work "The system refuses this file."
    Previous  → let n = shown_step s; with_step s (if 1u64 < n { n - 1u64 } else { 1u64 })
    Next      → let n = shown_step s; with_step s (if n < s.scene.steps { n + 1u64 } else { n })
    Smooth    → { items = s.items, scene = s.scene, chosen = s.chosen, draft = s.draft, view = s.view, time = s.time, paused = s.paused, speed = s.speed
                , smooth = not s.smooth, saved = s.saved, page = s.page, browser = s.browser, work = s.work, report = s.report }
    Write_all[t] → with_items s (open_text (to_chars t)) false
    Page[n]   → { items = s.items, scene = s.scene, chosen = s.chosen, draft = s.draft, view = s.view, time = s.time, paused = s.paused, speed = s.speed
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
val on_screen : view⟨float32⟩ ⇒ box ⇒ vector32 ⇒ place = fun v b p {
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
val turn_message : rotation ⇒ message = fun r { Turn[r] }
val stop : message = Stop
val write_message : str ⇒ message = fun s { Write[s] }
val choose_message : uint64 ⇒ message = fun n { Choose[n] }
val go_message : uint64 ⇒ message = fun n { Go[n] }
val small_button : str ⇒ message ⇒ control⟨held,message⟩ = fun s m { button s m }
val mistakes_of : state ⇒ str = fun s {
  let wrong : bool = case s.draft { None → false | Some[d] → not d.good };
  if wrong { "This expression cannot be read yet: the scene keeps the last one." } else {
  case s.scene.mistakes { [] → s.report | m :: _ → concat (m.reason :: " " :: of_chars m.name :: []) } } }
// The parts of the window: the type of each one says what it remembers.
val picture_part : state ⇒ control⟨both⟨grip,{}⟩,message⟩ = fun s {
  labelled (fun t (b:box) clip { draw_labels t (view_for s b.width b.height) s.time b clip s.scene.labels })
    (trackball turn_message stop (canvas_for { grain = 4u64, smooth = s.smooth } 300u64 240u64 (fun w h { objects_of (view_for s w h) s.time s.scene.brush }))) }
type three_buttons = both⟨held,both⟨held,held⟩⟩
val three_of : control⟨held,message⟩ ⇒ control⟨held,message⟩ ⇒ control⟨held,message⟩ ⇒ control⟨three_buttons,message⟩ = fun a b c { beside a (beside b c) }
type time_state = both⟨three_buttons,both⟨gripped,three_buttons⟩⟩
val time_part : state ⇒ control⟨time_state,message⟩ = fun s {
  let size = three_of (small_button "+" Nearer) (small_button "–" Farther) (small_button (if s.smooth { "Smooth" } else { "Fast" }) Smooth);
  beside (three_of (small_button (if s.paused { "Play" } else { "Pause" }) Pause) (small_button "Slower" Slower) (small_button "Faster" Faster))
    (beside (slider 628u64 (f64_to_u64 (s.time *ᶠ 100f64)) go_message) size) }
type file_state = both⟨held,held⟩
val file_part : control⟨file_state,message⟩ = beside (small_button "Open" Open) (small_button "Write" Save)
// The buttons for the steps, if there are several ones. The keys F7 and F8 do the same.
type steps_state = both⟨both⟨both⟨held,both⟨{},held⟩⟩,{}⟩,{}⟩
val steps_part : state ⇒ control⟨steps_state,message⟩ = fun s {
  let name = concat ("Step " :: decimal (shown_step s) :: " of " :: decimal s.scene.steps :: []);
  either (1u64 < s.scene.steps) (beside (beside (small_button "<" Previous) (beside (label name) (small_button ">" Next))) space_beside) (empty_place 0u64 0u64) }
val step_keys : ∀s, control⟨s,message⟩ ⇒ control⟨s,message⟩ = fun c {
  let s such that c : control⟨s,message⟩;
  { start = c.start, writes = c.writes, width = c.width, height = c.height, draw = c.draw, react = fun t b e (s:s) {
      let sent : list⟨message⟩ = if is_function_key 7u64 e { Previous :: [] } else { if is_function_key 8u64 e { Next :: [] } else { [] } };
      case sent { [] → c.react t b e s | _ :: _ → { state = s, messages = sent, changed = false } } } } }
// Two pages: the declarations, one of which is changed, or the whole text. [file_law] says that this text is the one that the user writes.
type one_state = both⟨both⟨both⟨rail,listing⟩,both⟨grip,{}⟩⟩,both⟨rail,list⟨row_state⟩⟩⟩
type text_state = both⟨both⟨file_state,both⟨{},steps_state⟩⟩,both⟨both⟨one_state,editing⟩,{}⟩⟩
val page_message : uint64 ⇒ message = fun n { Page[n] }
val write_all : str ⇒ message = fun t { Write_all[t] }
val scene_colors : str ⇒ list⟨span⟩ =
  colors_of { comment = "#", keywords = "let" :: "surface" :: "curve" :: "point" :: "segment" :: "axes" :: "time" :: [] }
// The form of the declaration that is chosen. What is not a declaration yet is only a text.
val edit_message : edit ⇒ message = fun e { Edit[e] }
val rows_of_form : state ⇒ list⟨control⟨row_state,message⟩⟩ = fun s {
  case nth_item s.items s.chosen {
    Other[t] → first_row "text" (line_of_item Other[t]) write_message :: []
    Good[d]  → form_rows s.draft (surface_names s.items) d edit_message } }
// The ball shows the directions of the scene, and turns it.
val ball_of_view : state ⇒ control⟨both⟨grip,{}⟩,message⟩ = fun s {
  let v = s.view; ball 90u64 { right = xyz v.a1 v.a2 v.a3, up = xyz v.b1 v.b2 v.b3, near = xyz v.c1 v.c2 v.c3 } turn_message stop }
val close one_by_one : state ⇒ control⟨one_state,message⟩ = fun s {
  above (beside (scrolled_rows 80u64 (list_box (map line_of_item s.items) s.chosen choose_message)) (ball_of_view s)) (scrollable 130u64 (column new_row (rows_of_form s))) }
val close whole_text : state ⇒ control⟨editing,message⟩ = fun s { editor 7u64 scene_colors (of_chars (text_of s.items)) write_all }
val text_part : state ⇒ control⟨text_state,message⟩ = fun s {
  above (beside file_part (beside (tab_bar ("Declarations" :: "Text" :: []) s.page page_message) (steps_part s))) (above (either (s.page =? 0u64) (one_by_one s) (whole_text s)) (label (mistakes_of s))) }
type scene_part = both⟨hiding,split_state⟨both⟨grip,{}⟩,both⟨time_state,text_state⟩⟩⟩
type window_state = both⟨both⟨scene_part,browser_state⟩,asked⟩
// These two are closed for the same reason as [step].
val close scene_window : state ⇒ control⟨scene_part,message⟩ = fun s {
  step_keys (hide_second (picture_part s) (margin 10u64 (split_above (picture_part s) (above (time_part s) (text_part s))))) }
val browse_message : browse ⇒ message = fun b { Browse[b] }
val close overwrite : control⟨asked,message⟩ =
  question "This file exists. Do you want to replace it?" { yes = "Replace", on_yes = Answer[true], no = "Cancel", on_no = Answer[false] }
val close leave : control⟨asked,message⟩ =
  question "The scene is not in a file. Do you want to quit?" { yes = "Quit", on_yes = Quit, no = "Stay", on_no = Stay }
val asked_of : state ⇒ control⟨asked,message⟩ = fun s { case s.work { Leaving → leave | _ → overwrite } }
val window_of : state ⇒ control⟨window_state,message⟩ = fun s {
  with_dialog (is_asking s) (asked_of s) (with_dialog (is_choosing s) (file_dialog (case s.work { Choose_read → "Open" | _ → "Write" }) s.browser browse_message) (scene_window s)) }

val first_text : str = "let a = 0.5 + 0.3 * sin(time);\nsurface s = x^2 + y^2 - z^2 - a;\ncurve c = z, on = s;\naxes l = 1.5;\n"
//// The command line ////////////////////////////////////////////////////////

type wishes = { file : str ; width : uint64 ; height : uint64 ; time : float64 ; paused : bool ; speed : float64 ; smooth : bool ; step : uint64 }
val first_wishes : wishes = { file = "", width = 760u64, height = 800u64, time = 0f64, paused = false, speed = 1f64, smooth = true, step = 1u64 }
val pixels : (uint64 ⇒ wishes ⇒ wishes) ⇒ str ⇒ wishes ⇒ option⟨wishes⟩ = fun f t w {
  let n = read_number 10u64 t 0u64; if 200u64 ≤ n && n ≤ 10000u64 { Some[f n w] } else { None } }
val step_wish : str ⇒ wishes ⇒ option⟨wishes⟩ = fun t w { let n = read_number 10u64 t 0u64; if n =? 0u64 { None } else { Some[{ (w : wishes) with step = n }] } }
val number : (float64 ⇒ wishes ⇒ wishes) ⇒ str ⇒ wishes ⇒ option⟨wishes⟩ = fun f t w { case f64_of_string t { None → None | Some[x] → Some[f x w] } }
val choices : list⟨choice_of⟨wishes⟩⟩ =
  { name = "width", wanted = "a number of pixels", help = "the width of the window, from 200", act = pixels (fun n w { { (w : wishes) with width = n } }) }
  :: { name = "height", wanted = "a number of pixels", help = "the height of the window, from 200", act = pixels (fun n w { { (w : wishes) with height = n } }) }
  :: { name = "time", wanted = "a number", help = "the time at the beginning, from 0 to 6.28", act = number (fun x w { { (w : wishes) with time = x } }) }
  :: { name = "speed", wanted = "a number", help = "the speed of the time, 1 if it is not given", act = number (fun x w { { (w : wishes) with speed = x } }) }
  :: { name = "step", wanted = "a number", help = "the step at the beginning, 1 if it is not given", act = step_wish }
  :: { name = "pause", wanted = "", help = "the time does not start", act = fun _ w { Some[{ (w : wishes) with paused = true }] } }
  :: { name = "fast", wanted = "", help = "one point for each pixel, without smooth edges", act = fun _ w { Some[{ (w : wishes) with smooth = false }] } } :: []
val help_line : str = "pmlsurf [options] [scene.surf]"

val program_of : wishes ⇒ str ⇒ str ⇒ app⟨state,message⟩ = fun w name text {
  let d = open_text (to_chars text);
  let front : view⟨float32⟩ = { a1 = 1f32, a2 = 0f32, a3 = 0f32, b1 = 0f32, b2 = 1f32, b3 = 0f32, c1 = 0f32, c2 = 0f32, c3 = 1f32, far = 2f32, wide = 1f32, tall = 480f32 };
  { start = { items = d, scene = scene_of d w.step, chosen = 0u64, draft = None, view = turn (turn front (small_turn 0.2f32 0f32)) (small_turn 0f32 -0.15f32), time = w.time, paused = w.paused, speed = w.speed
            , smooth = w.smooth, saved = true, page = 0u64, browser = browser_at name, work = No_work, report = "" }
  , step = step, ending = { finished = is_gone, asked = close_messages }, clock = { running = fun s { not s.paused }, tick = fun n { Tick[n] :: [] } }, effects = { wanted = is_wanted, perform = perform }
  , view = window_of } }

val start_with : wishes ⇒ꜝ {} = fun w {
  try fail {
    let text : str = if length w.file =? 0u64 { first_text } else { read_file w.file fail };
    run_app (program_of w (if length w.file =? 0u64 { "scene.surf" } else { w.file }) text) "PMLSurf" w.width w.height fail
  } with e { print_str (if length w.file =? 0u64 { "" } else { concat (w.file :: ": " :: []) }); print_str (error_name e); print "\n" } }
// The scene is the argument, or the value of the variable SCENE.
val main : {} =
  let w : wishes = case variable "SCENE" { None → first_wishes | Some[n] → { (first_wishes : wishes) with file = n } };
  case read_options choices (fun f w { { (w : wishes) with file = f } }) (arguments {}) w {
    Help       → print_str (help_text help_line choices)
    Mistake[m] → print_str m; print "\n"; print_str help_line; print "\n"
    Chosen[w]  → start_with w }

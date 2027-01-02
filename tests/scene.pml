// Draws the scenes with the card, at some times.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.float32
include lib.float64
include lib.string
include lib.string_print
include lib.chars
include lib.error
include lib.file
include lib.shader
include lib.picture
include lib.scene
include lib.card
include surf.expression
include surf.term
include surf.surface
include surf.figures
include surf.file
include surf.paint

val eye : view⟨float32⟩ =
  { a1 = 0.9f32, a2 = 0f32, a3 = 0.43588989f32, b1 = -0.13076697f32, b2 = 0.9539392f32, b3 = 0.27f32, c1 = -0.41581250f32, c2 = -0.3f32, c3 = 0.85854528f32
  , far = 2f32, wide = 1f32, tall = 480f32 }
val rec print_mistakes : list⟨mistake⟩ → {} = fun l {
  case l { [] → {} | m :: l → print_mistakes l; print "WRONG "; print_str m.reason; print " "; print_str (of_chars m.name); print "\n" } }
val draw_scene_file : card ⇒ str ⇒ str ⇒ float64 ⇒ fails⟨io_error⟩ →ꜝ {} = fun c name out time fail {
  let t = read_file name fail; let d = open_text (to_chars t); let s = scene_from empty_scene d;
  if str_equal (of_chars (text_of d)) t { {} } else { print "WRONG text\n" };
  print_mistakes s.mistakes; let l : scene⟨{}⟩ = objects_of eye time s.figures;
  let r = card_scene c true l 480u64 480u64; if r.good { print "ok " } else { print "WRONG "; print_str (card_message c) };
  print_str name; print "\n"; write_file out (ppm r.picture) fail }
val main : {} =
  let c = open_card {};
  if card_works c {
    try fail {
      draw_scene_file c "scenes/first.surf" "first.ppm" 0f64 fail; draw_scene_file c "scenes/dandelin.surf" "dandelin.ppm" 2.2f64 fail
    } with e { print_str (error_name e); print "\n" }
  } else { print_str (card_message c); print "\n" }

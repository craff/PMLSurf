// Some surfaces drawn by the processor and by the card: almost all the points must be the same.
include lib.bool
include lib.option
include lib.list
include lib.uint8
include lib.uint64
include lib.uint64_proofs
include lib.uint64_rec
include lib.float32
include lib.string
include lib.string_print
include lib.chars
include lib.shader
include lib.picture
include lib.scene
include lib.card
include surf.polynomial
include surf.surface

val eye : view⟨float32⟩ =
  { a1 = 0.825f32, a2 = 0f32, a3 = -0.565f32, b1 = -0.24f32, b2 = 0.905f32, b3 = -0.35f32, c1 = 0.511f32, c2 = 0.424f32, c3 = 0.747f32, far = 2.2f32 }
val differ : uint64 ⇒ uint64 ⇒ bool = fun a b { if a ≤ b { 2u64 < b - a } else { 2u64 < a - b } }
val rec #loop differences : ∀o, sized64⟨o⟩ ⇒ str ⇒ str ⇒ uint64 ⇒ uint64 = fun k s t n {
  case k {
    0u64     → n
    k + 1u64 →
      let i = 4u64 * k.int; let byte : str ⇒ uint64 ⇒ uint64 = fun s j { u8_to_u64 (at s (i + j)) };
      let bad = fun j { differ (byte s j) (byte t j) }; let empty = byte s 3u64 =? 0u64;
      differences k s t (if byte s 3u64 =? byte t 3u64 && (empty || not (bad 0u64 || bad 1u64 || bad 2u64)) { n } else { n + 1u64 }) } }
val compare_surface : card ⇒ str ⇒ str ⇒ uint64 ⇒ꜝ {} = fun c name s most {
  case parse_all s {
    Wrong[_] → print "WRONG, not a polynomial: "; print_str name; print "\n"
    Read[r]  →
      let l : scene⟨{}⟩ = { shape = surface r.value, layout = view_layout, values = eye, click = None } :: []; let w = 320u64;
      let q = card_scene c l w w; let p = draw_points 1u64 (fun x y { color_of black x y (look l x y) }) w w;
      let n = differences (sized (w * w)) q.picture.bytes p.bytes 0u64;
      if q.good && n ≤ most { print "ok " } else { print "WRONG " }; print_str name; print " "; print_str (decimal n); print "\n";
      if q.good { {} } else { print_str (card_message c) } } }
val main : {} =
  let c = open_card {};
  if card_works c {
    compare_surface c "sheet" "x^2 + y^2 - z^2 - 0.5" 100u64; compare_surface c "cone" "x^2 + y^2 - z^2" 100u64;
    compare_surface c "torus" "(x^2 + y^2 + z^2 + 0.5)^2 - 3(x^2 + y^2)" 100u64;
    compare_surface c "cubic" "x^3 + y^3 + z^3 + 1 - 0.25(x + y + z + 1)^3" 100u64; compare_surface c "double" "(x^2 + y^2 + z^2 - 1.5)^2" 1000000u64;
    compare_surface c "whitney" "x^2 - y^2 z" 100u64; compare_surface c "near" "(z - 0.3)^2 - 0.0001" 100u64;
    compare_surface c "barth" "4(2.618x^2 - y^2)(2.618y^2 - z^2)(2.618z^2 - x^2) - 4.236(x^2 + y^2 + z^2 - 1)^2" 100u64
  } else { print_str (card_message c); print "\n" }

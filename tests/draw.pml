// Some surfaces drawn by the processor, and their shaders for the card.
include lib.bool
include lib.list
include lib.uint64
include lib.float32
include lib.float_string
include lib.string
include lib.string_print
include lib.chars
include lib.error
include lib.file
include lib.environment
include lib.shader
include lib.picture
include surf.polynomial
include surf.surface
val eye : view⟨float32⟩ =
  { a1 = 0.825f32, a2 = 0f32, a3 = -0.565f32, b1 = -0.24f32, b2 = 0.905f32, b3 = -0.35f32, c1 = 0.511f32, c2 = 0.424f32, c3 = 0.747f32, far = 2.2f32 }
val one : str ⇒ str ⇒ fails⟨io_error⟩ →ꜝ {} = fun name s fail {
  case parse_all s {
    Wrong[_] → print_str name; print " is not a polynomial\n"
    Read[r]  →
      write_file (concat (name :: ".wgsl" :: [])) (wgsl view_layout (surface r.value)) fail;
      write_file (concat (name :: ".values" :: [])) (concat (map (fun x { concat (f32_to_string x :: "\n" :: []) }) (view_layout.write eye))) fail;
      write_file (concat (name :: ".ppm" :: [])) (ppm (draw (surface r.value) eye 320u64 320u64)) fail } }
val main : {} =
  try fail {
    // the checker stops at a function of C
    let _ = variable "HOME";
    one "sheet" "x^2 + y^2 - z^2 - 0.5" fail; one "cone" "x^2 + y^2 - z^2" fail;
    one "torus" "(x^2 + y^2 + z^2 + 0.5)^2 - 3(x^2 + y^2)" fail; one "cubic" "x^3 + y^3 + z^3 + 1 - 0.25(x + y + z + 1)^3" fail;
    one "double" "(x^2 + y^2 + z^2 - 1.5)^2" fail; one "whitney" "x^2 - y^2 z" fail; one "near" "(z - 0.3)^2 - 0.0001" fail;
    one "barth" "4(2.618x^2 - y^2)(2.618y^2 - z^2)(2.618z^2 - x^2) - 4.236(x^2 + y^2 + z^2 - 1)^2" fail
  } with e { print_str (error_name e); print "\n" }

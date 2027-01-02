// What the declarations of a scene mean: surfaces with their colors, and texts.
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

// Where [function] is zero and where no function of [bounds] is positive. A color is three terms. Without an opacity, the figure hides what is
// behind it. [hidden]: it is in the scene, but not at this step.
type color3 = { red : term ; green : term ; blue : term }
type curve = { function : term ; color : color3 ; width : term }
// A ball that has all of a figure.
type ball_around = { x : term ; y : term ; z : term ; radius : term }
type figure = { name : chars ; function : term ; bounds : list⟨term⟩ ; color : color3 ; back : color3 ; opacity : option⟨term⟩ ; curves : list⟨curve⟩ ; around : option⟨ball_around⟩ ; hidden : bool }
type text_label = { text : chars ; x : term ; y : term ; z : term }
type mistake = { reason : str ; name : chars }
// The last definitions and figures are at the beginning. [steps] is the number of steps of the scene.
type scene_state = { definitions : list⟨definition⟩ ; figures : list⟨figure⟩ ; labels : list⟨text_label⟩ ; mistakes : list⟨mistake⟩ ; steps : uint64 }
val empty_scene : scene_state = { definitions = [], figures = [], labels = [], mistakes = [], steps = 1u64 }

//// Terms ///////////////////////////////////////////////////////////////////

val plus_of : term ⇒ term ⇒ term = fun a b { Plus[{ left = a, right = b }] }
val minus_of : term ⇒ term ⇒ term = fun a b { Minus[{ left = a, right = b }] }
val times_of : term ⇒ term ⇒ term = fun a b { Times[{ left = a, right = b }] }
val constant_of : float64 ⇒ term = fun c { Constant[c] }
val rgb_of : float64 ⇒ float64 ⇒ float64 ⇒ color3 = fun r g b { { red = Constant[r], green = Constant[g], blue = Constant[b] } }
type point_of_terms = { x : term ; y : term ; z : term }
val here : point_of_terms = { x = X, y = Y, z = Z }
val from_to : point_of_terms ⇒ point_of_terms ⇒ point_of_terms = fun p q { { x = minus_of q.x p.x, y = minus_of q.y p.y, z = minus_of q.z p.z } }
val inner_of : point_of_terms ⇒ point_of_terms ⇒ term = fun p q { plus_of (plus_of (times_of p.x q.x) (times_of p.y q.y)) (times_of p.z q.z) }
val ball_of : point_of_terms ⇒ term ⇒ term = fun p r { let u = from_to p here; minus_of (inner_of u u) (times_of r r) }
// The radius at the point [p] of what has [size] pixels of diameter on the screen.
val radius_at : term ⇒ point_of_terms ⇒ term = fun size p {
  let m : uint64 ⇒ term ⇒ term = fun i a { times_of Camera[i] a };
  times_of (times_of Constant[0.5f64] size) (plus_of (plus_of (plus_of Camera[0u64] (m 1u64 p.x)) (m 2u64 p.y)) (m 3u64 p.z)) }
val plain_figure : chars ⇒ term ⇒ list⟨term⟩ ⇒ color3 ⇒ figure = fun n t b c { { name = n, function = t, bounds = b, color = c, back = c, opacity = None, curves = [], around = None, hidden = false } }
val dot_figure : chars ⇒ point_of_terms ⇒ term ⇒ color3 ⇒ figure = fun n p size c {
  let r = radius_at size p; { (plain_figure n (ball_of p r) [] c : figure) with around = Some[{ x = p.x, y = p.y, z = p.z, radius = r }] } }
// A segment from [p] to [q] is a cone, and a ball at each end: it has the same size everywhere on the screen.
// The function is the square of the distance to the line minus the one of the radius, times the one of the length.
val bar_of : chars ⇒ point_of_terms ⇒ point_of_terms ⇒ term ⇒ color3 ⇒ list⟨figure⟩ = fun n p q size c {
  let u = from_to p q; let v = from_to p here; let k = inner_of u u; let m = inner_of v u;
  let first = radius_at size p; let last = radius_at size q; let length = Apply[{ function = Root, argument = k }];
  let radius = plus_of (times_of first length) (times_of m Over[{ left = minus_of last first, right = length }]);
  let cone = minus_of (minus_of (times_of k (inner_of v v)) (times_of m m)) (times_of radius radius);
  let half = fun a b { times_of Constant[0.5f64] (plus_of a b) };
  let around : ball_around = { x = half p.x q.x, y = half p.y q.y, z = half p.z q.z, radius = half length (plus_of (plus_of first last) (plus_of first last)) };
  let bar : figure = { (plain_figure n cone (minus_of Constant[0f64] m :: minus_of m k :: []) c : figure) with around = Some[around] };
  bar :: dot_figure [] p size c :: dot_figure [] q size c :: [] }

//// The parts of a declaration //////////////////////////////////////////////

type property = { name : chars ; value : expression }
type declared = { header : expression ; value : expression ; properties : list⟨property⟩ }
// The first one is the value of the declaration.
val rec parts_of : expression ⇒ list⟨expression⟩ ⇒ list⟨expression⟩ = fun e l { 
  case e { Several[r] → let one : expression = r.right; parts_of r.left (one :: l) | _ → e :: l } }
val rec properties_of : list⟨expression⟩ ⇒ resolved⟨list⟨property⟩⟩ = fun l {
  case l { [] → Fine[[]] | e :: l →
    case e {
      Equation[r] →
        case r.left {
          Variable[n] → case properties_of l { Bad[b] → Bad[b] | Fine[p] → Fine[{ name = n, value = r.right } :: p] }
          _ → bad "the name of a property is expected" [] }
      _ → bad "a property with = is expected" [] } } }
val declared_of : expression ⇒ resolved⟨declared⟩ = fun e {
  case parts_of e [] { [] → bad "nothing" [] | f :: l →
    case f {
      Equation[r] → case properties_of l { Bad[b] → Bad[b] | Fine[p] → Fine[{ header = r.left, value = r.right, properties = p }] }
      _ → bad "a name and = are expected" [] } } }
val rec property_named : list⟨property⟩ ⇒ str ⇒ option⟨expression⟩ = fun l s {
  case l { [] → None | p :: l → if is_str p.name s { Some[p.value] } else { property_named l s } } }

val names_with : list⟨definition⟩ ⇒ list⟨chars⟩ ⇒ names = fun d a { { definitions = d, arguments = a } }
val one_term : list⟨definition⟩ ⇒ expression ⇒ resolved⟨term⟩ = fun d e {
  case resolve (names_with d []) e { Bad[b] → Bad[b] | Fine[l] →
    case l { [] → bad "nothing" [] | t :: k → if no_more k { Fine[t] } else { bad "one number is expected" [] } } } }
val three_terms : list⟨definition⟩ ⇒ expression ⇒ resolved⟨point_of_terms⟩ = fun d e {
  case resolve (names_with d []) e { Bad[b] → Bad[b] | Fine[l] →
    case l { z :: l → case l { y :: l → case l { x :: l → if no_more l { Fine[{ x = x, y = y, z = z }] } else { bad "three numbers are expected" [] }
      | [] → bad "three numbers are expected" [] } | [] → bad "three numbers are expected" [] } | [] → bad "three numbers are expected" [] } } }
val color_property : list⟨definition⟩ ⇒ list⟨property⟩ ⇒ str ⇒ color3 ⇒ resolved⟨color3⟩ = fun d l s c {
  case property_named l s { None → Fine[c] | Some[e] →
    case three_terms d e { Bad[b] → Bad[b] | Fine[p] → Fine[{ red = p.x, green = p.y, blue = p.z }] } } }
val number_property : list⟨definition⟩ ⇒ list⟨property⟩ ⇒ str ⇒ float64 ⇒ resolved⟨term⟩ = fun d l s c {
  case property_named l s { None → Fine[Constant[c]] | Some[e] → one_term d e } }
val opacity_property : list⟨definition⟩ ⇒ list⟨property⟩ ⇒ resolved⟨option⟨term⟩⟩ = fun d l {
  case property_named l "opacity" { None → Fine[None] | Some[e] → case one_term d e { Bad[b] → Bad[b] | Fine[t] → Fine[Some[t]] } } }
val terms_property : list⟨definition⟩ ⇒ list⟨property⟩ ⇒ str ⇒ resolved⟨list⟨term⟩⟩ = fun d l s {
  case property_named l s { None → Fine[[]] | Some[e] → resolve (names_with d []) e } }
val text_property : list⟨property⟩ ⇒ str ⇒ chars = fun l s { case property_named l s { None → [] | Some[e] → case e { Text[t] → t | _ → [] } } }

//// Each declaration ////////////////////////////////////////////////////////

val rec count_names : list⟨chars⟩ ⇒ uint64 = fun l { case l { [] → 0u64 | _ :: l → 1u64 + count_names l } }

val rec arguments_of : list⟨expression⟩ ⇒ resolved⟨list⟨chars⟩⟩ = fun l {
  case l { [] → Fine[[]] | e :: l →
    case e { Variable[n] → case arguments_of l { Bad[b] → Bad[b] | Fine[k] → Fine[n :: k] } | _ → bad "the name of an argument is expected" [] } } }
val simple_name : expression ⇒ resolved⟨chars⟩ = fun e { case e { Variable[n] → Fine[n] | _ → bad "a name is expected" [] } }

// What a declaration adds to the scene.
type outcome = resolved⟨scene_state⟩
val define : scene_state ⇒ declared ⇒ outcome = fun s d {
  let add : chars ⇒ list⟨chars⟩ ⇒ outcome = fun n a {
    case resolve (names_with s.definitions a) d.value { Bad[b] → Bad[b] | Fine[l] →
      let r : definition = { name = n, arity = count_names a, body = l };
      Fine[{ (s : scene_state) with definitions = r :: s.definitions }] } };
  case d.header {
    Variable[n] → add n []
    Call[c]     → case arguments_of (parts_of c.argument []) { Bad[b] → Bad[b] | Fine[a] → add c.name a }
    _           → bad "a name is expected after let" [] } }
val with_figures : scene_state ⇒ list⟨figure⟩ ⇒ list⟨text_label⟩ ⇒ scene_state = fun s f l {
  { (s : scene_state) with figures = app f s.figures, labels = app l s.labels } }
val label_at : chars ⇒ point_of_terms ⇒ list⟨text_label⟩ = fun t p { if no_more t { [] } else { { text = t, x = p.x, y = p.y, z = p.z } :: [] } }

val add_surface : scene_state ⇒ declared ⇒ outcome = fun s d {
  let k = s.definitions; let l = d.properties;
  case simple_name d.header { Bad[b] → Bad[b] | Fine[n] → case one_term k d.value { Bad[b] → Bad[b] | Fine[t] →
    case color_property k l "color" (rgb_of 0.95f64 0.65f64 0.2f64) { Bad[b] → Bad[b] | Fine[c] →
      case color_property k l "back" (rgb_of 0.3f64 0.6f64 0.95f64) { Bad[b] → Bad[b] | Fine[back] →
        case terms_property k l "bound" { Bad[b] → Bad[b] | Fine[g] → case opacity_property k l { Bad[b] → Bad[b] | Fine[opacity] →
          Fine[with_figures s ({ name = n, function = t, bounds = g, color = c, back = back, opacity = opacity, curves = [], around = None, hidden = false } :: []) []] } } } } } } }
val add_point : scene_state ⇒ declared ⇒ outcome = fun s d {
  let k = s.definitions; let l = d.properties;
  case simple_name d.header { Bad[b] → Bad[b] | Fine[n] → case three_terms k d.value { Bad[b] → Bad[b] | Fine[p] →
    case color_property k l "color" (rgb_of 0.9f64 0.15f64 0.15f64) { Bad[b] → Bad[b] | Fine[c] →
      case number_property k l "size" 10f64 { Bad[b] → Bad[b] | Fine[r] →
        Fine[with_figures s (dot_figure n p r c :: []) (label_at (text_property l "legend") p)] } } } } }
val add_segment : scene_state ⇒ declared ⇒ outcome = fun s d {
  let k = s.definitions; let l = d.properties;
  // the parentheses around each point are not in the expression: (p, q) is a pair, also if p is (a, b, c)
  case simple_name d.header { Bad[b] → Bad[b] | Fine[n] → case d.value { Several[m] →
      case three_terms k m.left { Bad[b] → Bad[b] | Fine[p] → case three_terms k m.right { Bad[b] → Bad[b] | Fine[q] →
        case color_property k l "color" (rgb_of 0.7f64 0.7f64 0.75f64) { Bad[b] → Bad[b] | Fine[c] →
          case number_property k l "size" 4f64 { Bad[b] → Bad[b] | Fine[r] → Fine[with_figures s (bar_of n p q r c) []] } } } }
    | _ → bad "two points are expected" [] } } }
val add_axes : scene_state ⇒ declared ⇒ outcome = fun s d {
  let zero = Constant[0f64]; let o : point_of_terms = { x = zero, y = zero, z = zero };
  case one_term s.definitions d.value { Bad[b] → Bad[b] | Fine[t] →
    let bar : point_of_terms ⇒ color3 ⇒ list⟨figure⟩ = fun p c { bar_of [] o p Constant[3f64] c };
    let px : point_of_terms = { x = t, y = zero, z = zero }; let py : point_of_terms = { x = zero, y = t, z = zero }; let pz : point_of_terms = { x = zero, y = zero, z = t };
    Fine[with_figures s (app (bar px (rgb_of 0.8f64 0.2f64 0.2f64)) (app (bar py (rgb_of 0.2f64 0.7f64 0.2f64)) (bar pz (rgb_of 0.2f64 0.3f64 0.9f64))))
      (app (label_at (to_chars "x") px) (app (label_at (to_chars "y") py) (label_at (to_chars "z") pz)))] } }
// A curve is on the surface that has the name [n].
val rec put_curve : list⟨figure⟩ ⇒ chars ⇒ curve ⇒ option⟨list⟨figure⟩⟩ = fun l n c {
  case l { [] → None | f :: l →
    if same_chars f.name n { Some[{ (f : figure) with curves = c :: f.curves } :: l] }
    else { case put_curve l n c { None → None | Some[m] → Some[f :: m] } } } }
val add_curve : scene_state ⇒ declared ⇒ outcome = fun s d {
  let k = s.definitions; let l = d.properties;
  case one_term k d.value { Bad[b] → Bad[b] | Fine[t] → case property_named l "on" { None → bad "a curve needs on = and the name of a surface" [] | Some[e] →
    case simple_name e { Bad[b] → Bad[b] | Fine[n] → case color_property k l "color" (rgb_of 1f64 1f64 1f64) { Bad[b] → Bad[b] | Fine[c] →
      case number_property k l "width" 3f64 { Bad[b] → Bad[b] | Fine[w] →
        case put_curve s.figures n { function = t, color = c, width = w } { None → bad "no surface is called" n | Some[f] →
          Fine[{ (s : scene_state) with figures = f }] } } } } } } }

val largest_step : uint64 ⇒ uint64 ⇒ uint64 = fun a b { if a ≤ b { b } else { a } }
// What a declaration added to [s], which gives [t], is only seen from a step until another one. A surface that is not seen can still have curves.
val at_step : uint64 ⇒ scene_state ⇒ scene_state ⇒ bool ⇒ list⟨property⟩ ⇒ outcome = fun n s t is_surface l {
  let whole : term ⇒ uint64 = fun t { let x = value_at (at_time 0f64) t; if 1f64 ≤ᶠ x && x ≤ᶠ 1000f64 { f64_to_u64 x } else { 1u64 } };
  case number_property s.definitions l "from" 1f64 { Bad[b] → Bad[b] | Fine[from] → case number_property s.definitions l "until" 0f64 { Bad[b] → Bad[b] | Fine[last] →
    let from = whole from; let ends : bool = case property_named l "until" { None → false | Some[_] → true }; let last = whole last;
    let steps = largest_step (largest_step t.steps from) (if ends { last + 1u64 } else { 1u64 });
    if from ≤ n && (not ends || n ≤ last) { Fine[{ (t : scene_state) with steps = steps }] } else {
      let figures : list⟨figure⟩ = if is_surface { case t.figures { [] → [] | f :: l → { (f : figure) with hidden = true } :: l } } else { s.figures };
      Fine[{ (t : scene_state) with figures = figures, labels = s.labels, steps = steps }] } } } }

val declare : uint64 ⇒ scene_state ⇒ chars ⇒ expression ⇒ scene_state = fun n s kind e {
  let r : outcome = case declared_of e { Bad[b] → Bad[b] | Fine[d] →
    let f : str ⇒ bool = is_str kind;
    let r : outcome = if f "let" { define s d } else { if f "surface" { add_surface s d } else { if f "curve" { add_curve s d } else { if f "point" { add_point s d } else {
    if f "segment" { add_segment s d } else { if f "axes" { add_axes s d } else { bad "no object is called" kind } } } } } };
    case r { Bad[b] → Bad[b] | Fine[t] → at_step n s t (f "surface") d.properties } };
  case r { Fine[s] → s | Bad[b] →
    { (s : scene_state) with mistakes = { reason = b.reason, name = b.name } :: s.mistakes } } }

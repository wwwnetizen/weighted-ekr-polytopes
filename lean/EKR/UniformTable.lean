/-
  Intersecting families of faces of the Platonic and Archimedean solids.
  Plain Lean 4, no Mathlib.

  A face is a pair (number of sides, set of corners). The set of corners is
  stored as a number in binary: bit v is 1 when corner v lies on the face.
-/

set_option maxRecDepth 100000

namespace Uniform

/-! ## 1. Definitions: read these carefully, Lean trusts them -/

abbrev Face := Nat × Nat

structure Solid where
  /-- how many corners -/
  corners : Nat
  /-- which kinds of faces occur, for example [3, 4] -/
  sizes : List Nat
  faces : List Face
  /-- how many faces of each kind a star has -/
  star : List Nat
  /-- the other maximal types, each with one family of that type -/
  others : List (List Nat × List Face)

/-- Two faces meet if they have a corner in common. -/
def meet (f g : Face) : Bool := f.2 &&& g.2 != 0

/-- The corners that lie on every face of the family `L`. -/
def common (S : Solid) (L : List Face) : Nat :=
  L.foldr (fun f m => f.2 &&& m) (2 ^ S.corners - 1)

/-- How many faces of each kind the family has. -/
def type (S : Solid) (L : List Face) : List Nat :=
  S.sizes.map fun n => L.countP fun f => f.1 == n

/-- Entry by entry, `s` is at most `t`. -/
def below : List Nat → List Nat → Bool
  | [], [] => true
  | a :: s, b :: t => decide (a ≤ b) && below s t
  | _, _ => false

/-- All faces through corner `v`. -/
def starAt (S : Solid) (v : Nat) : List Face := S.faces.filter fun f => f.2.testBit v

/-- One row of the table.
  * `bound`: an intersecting family has a common corner, or it has at most as many
    faces of each kind as one of the other types;
  * `stars`: every star has the type in the table;
  * `reached`: each other type belongs to an intersecting family with no common corner. -/
structure Table (S : Solid) : Prop where
  bound : ∀ L : List Face, L.Sublist S.faces → L.Pairwise (fun f g => meet f g) →
    common S L ≠ 0 ∨ ∃ t ∈ S.others, below (type S L) t.1 = true
  stars : ∀ v < S.corners, type S (starAt S v) = S.star
  reached : ∀ t ∈ S.others, t.2.Sublist S.faces ∧ t.2.Pairwise (fun f g => meet f g) ∧
    common S t.2 = 0 ∧ type S t.2 = t.1

/-! ## 2. A search through all families, and the proof that it misses none -/

def good (S : Solid) (L : List Face) : Bool :=
  common S L != 0 || S.others.any fun t => below (type S L) t.1

/-- Goes through every intersecting family made from `cur` and faces of the list. -/
def search (S : Solid) : List Face → List Face → Bool
  | [], cur => good S cur
  | f :: r, cur => search S r cur && (!(cur.all (meet f)) || search S r (f :: cur))

theorem search_all (S : Solid) : ∀ (r cur : List Face), search S r cur = true →
    ∀ L : List Face, L.Sublist r → L.Pairwise (fun f g => meet f g) →
      (∀ f ∈ L, ∀ g ∈ cur, meet f g = true) → good S (L.reverse ++ cur) = true := by
  intro r
  induction r with
  | nil =>
    intro cur h L hL _ _
    cases hL
    simpa [search] using h
  | cons f r ih =>
    intro cur h L hL hp hc
    simp only [search, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    cases hL with
    | cons _ h' => exact ih cur h.1 L h' hp hc
    | cons_cons _ h' =>
      rename_i L'
      have hall : cur.all (meet f) = true := by
        rw [List.all_eq_true]; exact fun g hg => hc f (by simp) g hg
      have h2 : search S r (f :: cur) = true := by
        rcases h.2 with h2 | h2
        · rw [hall] at h2; cases h2
        · exact h2
      rw [List.pairwise_cons] at hp
      have := ih (f :: cur) h2 L' h' hp.2 (by
        intro g hg k hk
        rcases List.mem_cons.1 hk with rfl | hk
        · have := hp.1 g hg
          simp only [meet, Nat.and_comm] at this ⊢
          exact this
        · exact hc g (by simp [hg]) k hk)
      simpa using this

theorem common_reverse (S : Solid) (L : List Face) : common S L.reverse = common S L := by
  unfold common
  apply List.Perm.foldr_eq' (List.reverse_perm L)
  intro x _ y _ z
  simp only [← Nat.and_assoc, Nat.and_comm x.2 y.2]

theorem type_reverse (S : Solid) (L : List Face) : type S L.reverse = type S L := by
  simp [type]

/-- Everything that Lean has to compute for one solid. -/
def check (S : Solid) : Bool :=
  search S S.faces [] &&
  (List.range S.corners).all (fun v => type S (starAt S v) == S.star) &&
  S.others.all fun t => t.2.isSublist S.faces &&
    decide (t.2.Pairwise fun f g => meet f g = true) && common S t.2 == 0 && type S t.2 == t.1

theorem sound (S : Solid) (h : check S = true) : Table S := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq, List.isSublist_iff_sublist] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, h2, fun t ht => ?_⟩
  · intro L hL hp
    have := search_all S _ _ h1 L hL hp (by simp)
    rw [List.append_nil] at this
    simp only [good, common_reverse, type_reverse, Bool.or_eq_true, bne_iff_ne,
      List.any_eq_true] at this
    exact this
  · obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h3 t ht
    exact ⟨a, b, c, d⟩


/-! ## 3. The 18 solids -/

/-- The tetrahedron. -/
def tetrahedron : Solid where
  corners := 4
  sizes := [3]
  faces := [
    (3, 7), (3, 11), (3, 13), (3, 14)]
  star := [3]
  others := [([4], [(3, 7), (3, 11), (3, 13), (3, 14)])]

/-- The cube. -/
def cube : Solid where
  corners := 8
  sizes := [4]
  faces := [
    (4, 15), (4, 51), (4, 85), (4, 170), (4, 204), (4, 240)]
  star := [3]
  others := []

/-- The octahedron. -/
def octahedron : Solid where
  corners := 6
  sizes := [3]
  faces := [
    (3, 7), (3, 11), (3, 21), (3, 25), (3, 38), (3, 42), (3, 52), (3, 56)]
  star := [4]
  others := [([4], [(3, 7), (3, 11), (3, 21), (3, 38)])]

/-- The dodecahedron. -/
def dodecahedron : Solid where
  corners := 20
  sizes := [5]
  faces := [
    (5, 79), (5, 179), (5, 1301), (5, 2602), (5, 20804), (5, 37448), (5, 74896),
    (5, 141472), (5, 345344), (5, 690688), (5, 839680), (5, 991232)]
  star := [3]
  others := []

/-- The icosahedron. -/
def icosahedron : Solid where
  corners := 12
  sizes := [3]
  faces := [
    (3, 7), (3, 11), (3, 21), (3, 73), (3, 81), (3, 38), (3, 138), (3, 162), (3, 276),
    (3, 292), (3, 584), (3, 648), (3, 1104), (3, 1296), (3, 2208), (3, 2336), (3, 1600),
    (3, 2688), (3, 3328), (3, 3584)]
  star := [5]
  others := [([4], [(3, 7), (3, 21), (3, 81), (3, 276)])]

/-- The truncated tetrahedron. -/
def truncatedTetrahedron : Solid where
  corners := 12
  sizes := [3, 6]
  faces := [
    (3, 13), (3, 50), (3, 1216), (3, 2816), (6, 215), (6, 811), (6, 3404), (6, 3760)]
  star := [1, 2]
  others := [([1, 3], [(3, 2816), (6, 811), (6, 3404), (6, 3760)]), ([0, 4], [(6, 215), (6, 811), (6, 3404), (6, 3760)])]

/-- The cuboctahedron. -/
def cuboctahedron : Solid where
  corners := 12
  sizes := [3, 4]
  faces := [
    (3, 19), (3, 37), (3, 74), (3, 140), (3, 784), (3, 1312), (3, 2624), (3, 3200),
    (4, 15), (4, 305), (4, 594), (4, 1188), (4, 2248), (4, 3840)]
  star := [2, 2]
  others := [([1, 3], [(3, 784), (4, 305), (4, 594), (4, 3840)])]

/-- The truncated cube. -/
def truncatedCube : Solid where
  corners := 24
  sizes := [3, 8]
  faces := [
    (3, 261), (3, 522), (3, 1104), (3, 2208), (3, 331776), (3, 663552), (3, 5259264),
    (3, 10518528), (8, 255), (8, 209667), (8, 1332500), (8, 2665000), (8, 12635328),
    (8, 16711680)]
  star := [1, 2]
  others := [([1, 3], [(3, 331776), (8, 209667), (8, 1332500), (8, 16711680)])]

/-- The truncated octahedron. -/
def truncatedOctahedron : Solid where
  corners := 24
  sizes := [4, 6]
  faces := [
    (4, 15), (4, 66320), (4, 136224), (4, 272448), (4, 573568), (4, 15728640), (6, 1331),
    (6, 2645), (6, 20650), (6, 41164), (6, 3343616), (6, 5573120), (6, 11161600),
    (6, 13410304)]
  star := [1, 2]
  others := []

/-- The rhombicuboctahedron. -/
def rhombicuboctahedron : Solid where
  corners := 24
  sizes := [3, 4]
  faces := [
    (3, 81), (3, 162), (3, 1284), (3, 2568), (3, 1069056), (3, 2138112), (3, 4521984),
    (3, 9043968), (4, 15), (4, 51), (4, 325), (4, 650), (4, 3084), (4, 12336), (4, 20560),
    (4, 41120), (4, 82240), (4, 164480), (4, 328960), (4, 657920), (4, 789504),
    (4, 3158016), (4, 5324800), (4, 10649600), (4, 13369344), (4, 15728640)]
  star := [1, 3]
  others := [([1, 3], [(3, 1069056), (4, 20560), (4, 3158016), (4, 5324800)])]

/-- The truncated cuboctahedron. -/
def truncatedCuboctahedron : Solid where
  corners := 48
  sizes := [4, 6, 8]
  faces := [
    (4, 771), (4, 5140), (4, 10280), (4, 49344), (4, 84213760), (4, 168427520),
    (4, 1347420160), (4, 2694840320), (4, 3311419785216), (4, 22076131901440),
    (4, 44152263802880), (4, 211930866253824), (6, 328965), (6, 657930), (6, 5263440),
    (6, 10526880), (6, 5519116861440), (6, 11038233722880), (6, 88305869783040),
    (6, 176611739566080), (8, 255), (8, 12935430912), (8, 86236206080), (8, 172472412160),
    (8, 827867578368), (8, 280375465082880)]
  star := [1, 1, 1]
  others := []

/-- The snub cube. -/
def snubCube : Solid where
  corners := 24
  sizes := [3, 4]
  faces := [
    (3, 2097665), (3, 5121), (3, 69633), (3, 2162689), (3, 1048834), (3, 10242),
    (3, 139266), (3, 1179650), (3, 16644), (3, 8390660), (3, 278532), (3, 8650756),
    (3, 33288), (3, 4195336), (3, 557064), (3, 4718600), (3, 16656), (3, 1048848),
    (3, 69648), (3, 1114128), (3, 33312), (3, 2097696), (3, 139296), (3, 2228256),
    (3, 5184), (3, 4195392), (3, 278592), (3, 4456512), (3, 10368), (3, 8390784),
    (3, 557184), (3, 8913024), (4, 1545), (4, 2310), (4, 20560), (4, 41120), (4, 3342336),
    (4, 13369344)]
  star := [4, 1]
  others := [([4, 0], [(3, 1048834), (3, 16656), (3, 1048848), (3, 1114128)]), ([3, 1], [(3, 1048834), (3, 1179650), (3, 1048848), (4, 2310)])]

/-- The icosidodecahedron. -/
def icosidodecahedron : Solid where
  corners := 30
  sizes := [3, 5]
  faces := [
    (3, 11), (3, 21), (3, 546), (3, 1092), (3, 2184), (3, 4368), (3, 8288), (3, 65920),
    (3, 147968), (3, 295936), (3, 542720), (3, 1085440), (3, 6299648), (3, 25231360),
    (3, 35782656), (3, 71565312), (3, 143130624), (3, 286261248), (3, 704643072),
    (3, 872415232), (5, 103), (5, 409), (5, 18954), (5, 37908), (5, 2236960), (5, 4465728),
    (5, 8980608), (5, 17895680), (5, 168443904), (5, 336887808), (5, 643825664),
    (5, 964689920)]
  star := [2, 2]
  others := [([1, 3], [(3, 2184), (5, 409), (5, 18954), (5, 8980608)])]

/-- The truncated dodecahedron. -/
def truncatedDodecahedron : Solid where
  corners := 60
  sizes := [3, 10]
  faces := [
    (3, 21), (3, 42), (3, 66624), (3, 133248), (3, 266496), (3, 532992), (3, 4243456),
    (3, 137363456), (3, 8866758656), (3, 17733517312), (3, 35467034624), (3, 70934069248),
    (3, 828928688128), (3, 52913997086720), (3, 1197368162648064), (3, 2394736325296128),
    (3, 4789472650592256), (3, 9578945301184512), (3, 378302368699121664),
    (3, 756604737398243328), (10, 52431), (10, 3158835), (10, 1384448340),
    (10, 2768896680), (10, 71756031280128), (10, 143507763398656), (10, 303637177044992),
    (10, 607136780918784), (10, 95707033931612160), (10, 191414067863224320),
    (10, 922323954570362880), (10, 1095271910939295744)]
  star := [1, 2]
  others := [([1, 3], [(3, 266496), (10, 3158835), (10, 1384448340), (10, 303637177044992)])]

/-- The truncated icosahedron. -/
def truncatedIcosahedron : Solid where
  corners := 60
  sizes := [5, 6]
  faces := [
    (5, 5141), (5, 10282), (5, 4243648), (5, 134415104), (5, 283744927744),
    (5, 567489855488), (5, 1134979710976), (5, 2269959421952), (5, 3390898155028480),
    (5, 13563712879198208), (5, 378654212420009984), (5, 757308424840019968), (6, 207),
    (6, 819), (6, 8668228), (6, 17336456), (6, 34672912), (6, 69345824), (6, 1343493120),
    (6, 2686986240), (6, 4410944012288), (6, 8817588862976), (6, 17764152573952),
    (6, 35390731976704), (6, 353219452600320), (6, 706438905200640),
    (6, 19215348674854912), (6, 38430697349709824), (6, 76861394699419648),
    (6, 153722789398839296), (6, 922112023704109056), (6, 1094374709451030528)]
  star := [1, 2]
  others := []

/-- The rhombicosidodecahedron. -/
def rhombicosidodecahedron : Solid where
  corners := 60
  sizes := [3, 4, 5]
  faces := [
    (3, 21), (3, 42), (3, 67648), (3, 135296), (3, 270592), (3, 541184), (3, 3146752),
    (3, 201359360), (3, 17452498944), (3, 34904997888), (3, 69809995776),
    (3, 139619991552), (3, 17605070946304), (3, 563774587142144), (3, 1162183790559232),
    (3, 2324367581118464), (3, 4648735162236928), (3, 9297470324473856),
    (3, 378302368699121664), (3, 756604737398243328), (4, 15), (4, 2129), (4, 4258),
    (4, 8468), (4, 16936), (4, 1115200), (4, 2229376), (4, 67404032), (4, 134775296),
    (4, 272697344), (4, 545394688), (4, 1090789376), (4, 2181578752), (4, 12888047616),
    (4, 85920317440), (4, 171840634880), (4, 824835047424), (4, 36301332021248),
    (4, 72602664042496), (4, 145205328084992), (4, 290410656169984), (4, 1144595899482112),
    (4, 2271599612919808), (4, 5071222505209856), (4, 9579495056998400),
    (4, 91233076826341376), (4, 182466153652682752), (4, 310889111776919552),
    (4, 621778223553839104), (4, 1080863910568919040), (5, 1219), (5, 33548),
    (5, 20981776), (5, 41963552), (5, 1104076144640), (5, 2208152289280),
    (5, 4674065530880), (5, 9348131061760), (5, 18190406269272064), (5, 36380812538544128),
    (5, 219568074020356096), (5, 878764877290668032)]
  star := [1, 2, 1]
  others := [([1, 3, 0], [(3, 270592), (4, 8468), (4, 67404032), (4, 1090789376)])]

/-- The truncated icosidodecahedron. -/
def truncatedIcosidodecahedron : Solid where
  corners := 120
  sizes := [4, 6, 10]
  faces := [
    (4, 15), (4, 69904), (4, 139808), (4, 279616), (4, 559232), (4, 73032269824),
    (4, 146064539648), (4, 4415297683456), (4, 8830595366912), (4, 1143767239229440),
    (4, 2287534478458880), (4, 72129063367475200), (4, 144258126734950400),
    (4, 3459608938750672896), (4, 92256238366684610560), (4, 184512476733369221120),
    (4, 3542639553280689045504), (4, 309791968254417614091059200),
    (4, 619583936508835228182118400), (4, 1239168149718831562007511040),
    (4, 2478336299437663124015022080), (4, 84199341042383418674259165184),
    (4, 168398682084766837348518330368), (4, 336801897641357229556441808896),
    (4, 673603795282714459112883617792), (4, 5538365472397134255139096304287744),
    (4, 11076730944794268510278192608575488), (4, 22153461889588537020556385217150976),
    (4, 44306923779177074041112770434301952), (4, 1246151246048358630847319119012823040),
    (6, 1365), (6, 2730), (6, 279442427904), (6, 558884855808), (6, 1117769711616),
    (6, 2235539423232), (6, 844631138893824), (6, 864704322795995136),
    (6, 4745430560053502410752), (6, 9490861120107004821504), (6, 19258490955314063474688),
    (6, 38516981910628126949376), (6, 14855507148474505555580289024),
    (6, 59435632537308490897488347136), (6, 21629617496448554245830312198144),
    (6, 43259234992897108491660624396288), (6, 86518469985794216983321248792576),
    (6, 173036939971588433966642497585152), (6, 442967825743752482059007968086589440),
    (6, 885935651487504964118015936173178880), (10, 53489715), (10, 213958860),
    (10, 22605960409580800), (10, 45211920819161600), (10, 19720608198478884222533632),
    (10, 39441216396957768445067264), (10, 83417357653228794746503168),
    (10, 166834715306457589493006336), (10, 1628932568742027953783324016640000),
    (10, 3257865137484055907566648033280000), (10, 264868239553855178283903233965424640),
    (10, 1059472958215420713135612935861698560)]
  star := [1, 1, 1]
  others := []

/-- The snub dodecahedron. -/
def snubDodecahedron : Solid where
  corners := 60
  sizes := [3, 5]
  faces := [
    (3, 2098177), (3, 536871937), (3, 536887297), (3, 2162689), (3, 4130), (3, 524322),
    (3, 5122), (3, 2098178), (3, 17180393476), (3, 4398047035396), (3, 17196646404),
    (3, 4398113619972), (3, 4136), (3, 32840), (3, 8388680), (3, 36872), (3, 68727865360),
    (3, 17592194433040), (3, 17592454479888), (3, 70866960400), (3, 17180393504),
    (3, 32960), (3, 68727865408), (3, 4194944), (3, 1073742464), (3, 4227200),
    (3, 2200096997632), (3, 281476050452736), (3, 281483566645504), (3, 2473901162752),
    (3, 4196864), (3, 2200096997888), (3, 536889344), (3, 137438971904), (3, 541067264),
    (3, 140737488494592), (3, 140874927316992), (3, 9007336693702656),
    (3, 9008298766376960), (3, 140874927325184), (3, 34360066048), (3, 8796093349888),
    (3, 34361901056), (3, 79164837330944), (3, 149533581508608), (3, 1196268651151360),
    (3, 34361049088), (3, 79164837462016), (3, 4398114668544), (3, 562950021578752),
    (3, 4432407298048), (3, 17592471257088), (3, 4503599912583168), (3, 17609382690816),
    (3, 144115188243628032), (3, 576495936709066752), (3, 144678138062831616),
    (3, 577023702290399232), (3, 144678138096386048), (3, 72057598467112960),
    (3, 76561193799516160), (3, 148618787837444096), (3, 76561193933733888),
    (3, 281485714128896), (3, 18014409246900224), (3, 281545843671040),
    (3, 36029351069745152), (3, 54043199823413248), (3, 90071996842377216),
    (3, 54043204118380544), (3, 2253174203219968), (3, 9008573644275712),
    (3, 9009673155903488), (3, 288266110279614464), (3, 38281146588463104),
    (3, 290482725721210880), (3, 290483275477024768), (3, 289391460430643200),
    (3, 577621836582354944), (3, 577657020954443776), (5, 149533581459457),
    (5, 4432408870914), (5, 148618787787112452), (5, 17609374302248),
    (5, 90071994963329040), (5, 281544769929408), (5, 38280880300491008),
    (5, 9009535716952576), (5, 541103104), (5, 289357375570321408),
    (5, 577094071002333184), (5, 35738590642176)]
  star := [4, 1]
  others := [([4, 0], [(3, 4130), (3, 524322), (3, 5122), (3, 4136)]), ([3, 1], [(3, 4130), (3, 5122), (3, 2098178), (5, 541103104)])]

/-! ## 4. The table, checked by Lean -/

theorem tetrahedron_ok : Table tetrahedron := sound _ (by decide +kernel)
theorem cube_ok : Table cube := sound _ (by decide +kernel)
theorem octahedron_ok : Table octahedron := sound _ (by decide +kernel)
theorem dodecahedron_ok : Table dodecahedron := sound _ (by decide +kernel)
theorem icosahedron_ok : Table icosahedron := sound _ (by decide +kernel)
theorem truncatedTetrahedron_ok : Table truncatedTetrahedron := sound _ (by decide +kernel)
theorem cuboctahedron_ok : Table cuboctahedron := sound _ (by decide +kernel)
theorem truncatedCube_ok : Table truncatedCube := sound _ (by decide +kernel)
theorem truncatedOctahedron_ok : Table truncatedOctahedron := sound _ (by decide +kernel)
theorem rhombicuboctahedron_ok : Table rhombicuboctahedron := sound _ (by decide +kernel)
theorem truncatedCuboctahedron_ok : Table truncatedCuboctahedron := sound _ (by decide +kernel)
theorem snubCube_ok : Table snubCube := sound _ (by decide +kernel)
theorem icosidodecahedron_ok : Table icosidodecahedron := sound _ (by decide +kernel)
theorem truncatedDodecahedron_ok : Table truncatedDodecahedron := sound _ (by decide +kernel)
theorem truncatedIcosahedron_ok : Table truncatedIcosahedron := sound _ (by decide +kernel)
theorem rhombicosidodecahedron_ok : Table rhombicosidodecahedron := sound _ (by decide +kernel)
theorem truncatedIcosidodecahedron_ok : Table truncatedIcosidodecahedron := sound _ (by decide +kernel)
theorem snubDodecahedron_ok : Table snubDodecahedron := sound _ (by decide +kernel)

end Uniform


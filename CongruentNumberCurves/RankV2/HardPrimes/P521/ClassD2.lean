/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.SecondDescent
public import CongruentNumberCurves.RankV2.HardPrimes.CheckD2
public import CongruentNumberCurves.RankV2.HardPrimes.P521.ClassLemma

/-!
# The class `d = 2` of `E′ : Y² = X³ + 4·521²·X` (written by `gen_d2.py`)

`N² = 2·M⁴ + 2·521²·e⁴` has no solution with `M, e` coprime. `reduce` with `(r, s) = (1, 1)` and `m = 521` leaves the
cases A `(t₁, t₂) = (-1, -521)` and B `(-521, -1)`. In each case a rational tangent of `t₁·M² = q1` and a Gaussian
tangent of `t₁·M² + i·t₂·e² = (1 + i)(a + bi)²` give square classes (`classZ`, `classG`); their degenerate points are
excluded by hand, and `CheckD2.no_point2` refutes the rest modulo `521²` with the kernel check `chkBase`.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2.HardPrimes.P521.D2

open CongruentNumberCurves.RankV2.SecondDescent CongruentNumberCurves.RankV2.HardPrimes

/-- The squares modulo `521`. -/
def qrm : Nat := 5843433010579915215711798107646724145936872674176775772237638400255485012882379873207692159528962356147606937546242455072351767903727337048784891675009167158

theorem qrMul : qrMulOk 521 qrm = true := by decide +kernel

theorem qrSq : qrSqOk 521 qrm = true := by decide +kernel

/-- `jj² ≡ -1 (mod 521²)`, `11 + 20·jj ≡ 0 (mod 521)`. -/
def jj : Int := 25294

theorem hj : (((521 * 521 : Nat)) : Int) ∣ jj * jj + 1 := ⟨2357, by norm_num [jj]⟩

theorem kg_ne : ∀ x : clCV, cl_kg x ≠ 0 := by decide +kernel

/-- The Gaussian value of a form. -/
def gv (F : GForm) (M e a b : Int) : GaussianInt := ⟨F.re M e a b, F.im M e a b⟩

/-- Field width of the tables. -/
def W : Nat := 10

/-- A square root modulo `521` of every nonzero square, in fields of `W` bits. -/
def sqT : Nat := 53375184512636492187245457610814605322582906644779333850943055074907225373853317991524150073571621860966514799379580210735995148200811556293410921224975026342235858719905209843078421490120249241410430932643171870960150315782279113205091614358013604789988253449691679370353234478521579070842418239039481646561064584005455645494572824369811048570054314723151345963377431485776860290297707835312164328954369011625063025948867811303218593357240086844362718555711480213121029866331335165465960124982907879323323829139542305296322770162455502606163776320006445197264705420416635394694232093363523390876132957921805130080938065001486337980327557344547947885489533971973584709496494407416166277786751146371924418988384191330320799440229453579023320543493909559522805998377455355174745871291985108539310442258405445199680920064254490526940180292103287723456092926204029398075144513153365176755914109023113716188723225364595222479200630188072661253482311508431111108387712926766984287008418988894361395473507441795534623642428457728306357528299271789680356744098536603064547742220655017258900073354091261187800616716302107549852256697765675273870446136795409656595582228582664355732762589126265752689580545107783550063007576032517511457204475432503038261149219638123809321819556366470261786978715345179948388813194399352312389449232534042199033435502091779917748942385574849350311347938380627794803577219271994545504555740233842070528021032009642223597208185166092664798181090150881325235542992733039073807769627434268451397613085782874510765151756124122017320290825296338224128

theorem sqT_ok : sqTabOk 521 qrm sqT W = true := by decide +kernel

/-- The inverse modulo `521` of every nonzero residue, in fields of `W` bits. -/
def invT : Nat := 118084549965017351011680754340476175178467671014134670509057362494340285513029840330355361538158255925780321271441494569372759421638055941579424290671511803236172388258714625603718756889657281371952910100565239889651497872877518538242467089790087436429069648109672807836073494298725378800153614773244594780990837846228105632833038416001467621887066175962845088321715290117980084819426993933435257227204162619042466177663087403634446214739109882330920305345113546750241845795169801603029762544333951364237640079289484151852024442480978067783458177189463301471542256073911094009501009584261335945645370408136970780592436619552066693458647010007931709950527651089232013860835088114567029682858522507225233831508631020231382404073339124278627502682556566512373671130434900775144125605505559774095335175688293536210758635619850231362917379056225507721180897883006851134133909045759184413046859123441229439428477295370499584412797842439533536094689576036345277682124555079530383922103863839775414262855371962013149836508872275966251951854155344417183621334673397454221948599477611023881484940670456853046367802092118643148640461001345273922280511846642485791451348619609934078585072969427798503989619175450186852943241463517349777136932047027467532942372917243696976202822580122979954682599427127607934918991344213238533675754042926425454860995162628017522745874130096467396559037088831321917968171229530448366853002048723804417729917571540384617404356183447481502573704580899943547464504268533292445384703232012254155831955316743790435138804591316737115058056279567832712192

theorem invT_ok : invOk 521 invT W = true := by decide +kernel


/-! ## From the 12 cases of `reduce` to two -/

theorem q1_rot (r s a b : Int) : q1 r s b (-a) = -q1 r s a b := by unfold q1; ring

theorem q2_rot (r s a b : Int) : q2 r s b (-a) = -q2 r s a b := by unfold q2; ring

/-- n = 521, d = 2, G = 1, t = 2: no points modulo 2^3. -/
theorem e_case_521_2_G1_t2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 2 * (M * M) = 1 * q1 1 1 a b) (h2 : 1042 * (e * e) = 1 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 3) (AU := 4) (AZ := 1) (BA := 5) (BU := 4)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 521, d = 2, G = 1, t = (-2): no points modulo 2^3. -/
theorem e_case_521_2_G1_tm2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-2) * (M * M) = 1 * q1 1 1 a b) (h2 : (-1042) * (e * e) = 1 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 3) (AU := 64) (AZ := 1) (BA := 65) (BU := 64)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 521, d = 2, G = 1, t = 4: no points modulo 2^2. -/
theorem e_case_521_2_G1_t4 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 4 * (M * M) = 1 * q1 1 1 a b) (h2 : 2084 * (e * e) = 1 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 1) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 521, d = 2, G = 1, t = (-4): no points modulo 2^2. -/
theorem e_case_521_2_G1_tm4 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-4) * (M * M) = 1 * q1 1 1 a b) (h2 : (-2084) * (e * e) = 1 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 1) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 521, d = 2, G = 521, t = 2: no points modulo 2^3. -/
theorem e_case_521_2_G521_t2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 2 * (M * M) = 521 * q1 1 1 a b) (h2 : 1042 * (e * e) = 521 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 3) (AU := 4) (AZ := 1) (BA := 5) (BU := 4)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 521, d = 2, G = 521, t = (-2): no points modulo 2^3. -/
theorem e_case_521_2_G521_tm2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-2) * (M * M) = 521 * q1 1 1 a b) (h2 : (-1042) * (e * e) = 521 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 3) (AU := 64) (AZ := 1) (BA := 65) (BU := 64)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 521, d = 2, G = 521, t = 4: no points modulo 2^2. -/
theorem e_case_521_2_G521_t4 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 4 * (M * M) = 521 * q1 1 1 a b) (h2 : 2084 * (e * e) = 521 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 1) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 521, d = 2, G = 521, t = (-4): no points modulo 2^2. -/
theorem e_case_521_2_G521_tm4 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-4) * (M * M) = 521 * q1 1 1 a b) (h2 : (-2084) * (e * e) = 521 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 1) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

theorem reduce2 {M e N : ℤ} (hMe : IsCoprime M e)
    (hN : N * N = 2 * (M * M * (M * M)) + 2 * (521 * 521) * (e * e * (e * e))) :
    ∃ a b : ℤ, IsCoprime a b ∧
      ((-1 * M * M = q1 1 1 a b ∧ -521 * e * e = q2 1 1 a b) ∨
       (-1 * M * M = 521 * q1 1 1 a b ∧ -521 * e * e = 521 * q2 1 1 a b)) := by
  obtain ⟨a, b, G, t, hab, hG, hGm, -, htd, h1, h2⟩ :=
    reduce (r := 1) (s := 1) (m := 521) (N := N) (by norm_num) (by norm_num) hMe
      (by linear_combination hN)
  obtain ⟨hGd, hGe⟩ := pos_divisor_cases (m := 521) hG (by exact_mod_cast hGm) (by norm_num)
  obtain ⟨htd', hte⟩ := divisor_cases (k := 4)
    (by have := htd; norm_num at this ⊢; exact this) (by norm_num)
  rw [show Nat.divisors 521 = {1, 521} from by decide +kernel] at hGd
  rw [show Nat.divisors 4 = {1, 2, 4} from by decide +kernel] at htd'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hGd htd'
  rcases hGd with hx | hx <;> rw [hx] at hGe <;> push_cast at hGe <;> subst hGe <;>
    rcases htd' with hy | hy | hy <;> rw [hy] at hte <;> push_cast at hte <;>
    rcases hte with rfl | rfl
  · exact ⟨b, -a, hab.symm.neg_right, Or.inl ⟨by rw [q1_rot]; linear_combination -h1,
      by rw [q2_rot]; linear_combination -h2⟩⟩
  · exact ⟨a, b, hab, Or.inl ⟨by linear_combination h1, by linear_combination h2⟩⟩
  · exact (e_case_521_2_G1_t2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_521_2_G1_tm2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_521_2_G1_t4 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_521_2_G1_tm4 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact ⟨b, -a, hab.symm.neg_right, Or.inr ⟨by rw [q1_rot]; linear_combination -h1,
      by rw [q2_rot]; linear_combination -h2⟩⟩
  · exact ⟨a, b, hab, Or.inr ⟨by linear_combination h1, by linear_combination h2⟩⟩
  · exact (e_case_521_2_G521_t2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_521_2_G521_tm2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_521_2_G521_t4 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_521_2_G521_tm4 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim


/-! ## Case A: `-1·M² = q1(1, 1, a, b)`, `-521·e² = q2(1, 1, a, b)` -/

/-- The data of case A: rational tangent `T·S − 2·R² = 1·Q` (det 2), Gaussian tangent
`T·S − (1 + -1i)·R² = 521·Q` (det -542882 + 0i), and the 16 allowed patterns. -/
def CA : D2C := ⟨-1, -521, true, (1, 1, 1), (-1, 1, 1), ⟨5, 12, 0, -521, 29, -9⟩, ⟨12, -5, 521, 0, -9, -29⟩,
  522194440736971970281422507497503960548940364096791739207333879905747688189971122402822426253583575083481541799560301263511593320340489714832715535922699458489747500207959898525883181730987096579507803871324755627226397103473229638726391763089548120309091245243595486400018031121623347146876394885905411675171441535431483926302829156684458035178451468256626873651437895286399738977701485212379311994864916598402658897477103635695094663863263715656147393714992826314997131300356493930402031909297614876849531655668351632931434097545600446201646868694859957208179260820329589826694368821388567308649269144689956980666145441516875987903209034026319843703000067972284753403296739917049570185374253102182385566543350219544619908345202433282295895672385107711973406926937117154997604945393055941541881133766226339402776491562446714572365352968395704711734123709949452495863896489307228766476472748125405005691677147294862725953499556056259733939913310952773363929253174775039451824643591653252296727873898171380301359127437052528692510233895675128563363287053042893517522787463594442341434400029293442009375111690759721705138265717209490622975866887007967723706057568915964252586297923857480868703625511547947433810874017610059969036550145⟩

def RA : Int × Int × Int := (0, -1, 0)

def RGA : GForm := ⟨19, 10, 0, 0, 12, -5⟩

theorem tabA : ∀ κ ∈ cl_KL, ∀ x : clCV, ∀ f : Bool,
    (∀ c ∈ pattern 521 qrm jj f κ (cl_red (2 * κ)) (cl_kg x) (cl_kg (cl_redG (3, true, false, false) x)), c < 4) ∧
      bit CA.EM (idx (pattern 521 qrm jj f κ (cl_red (2 * κ)) (cl_kg x) (cl_kg (cl_redG (3, true, false, false) x))) 0) =
        true := by
  decide +kernel

theorem blkA_0 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 0 + k)) = true := by
  decide +kernel

theorem blkA_1 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 1 + k)) = true := by
  decide +kernel

theorem blkA_2 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 2 + k)) = true := by
  decide +kernel

theorem blkA_3 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 3 + k)) = true := by
  decide +kernel

theorem blkA_4 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 4 + k)) = true := by
  decide +kernel

theorem blkA_5 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 5 + k)) = true := by
  decide +kernel

theorem blkA_6 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 6 + k)) = true := by
  decide +kernel

theorem blkA_7 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 7 + k)) = true := by
  decide +kernel

theorem blkA_8 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 8 + k)) = true := by
  decide +kernel

theorem blkA_9 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 9 + k)) = true := by
  decide +kernel

theorem blkA_10 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 10 + k)) = true := by
  decide +kernel

theorem blkA_11 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 11 + k)) = true := by
  decide +kernel

theorem blkA_12 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 12 + k)) = true := by
  decide +kernel

theorem blkA_13 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 13 + k)) = true := by
  decide +kernel

theorem blkA_14 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 14 + k)) = true := by
  decide +kernel

theorem blkA_15 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 15 + k)) = true := by
  decide +kernel

theorem blkA_16 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 16 + k)) = true := by
  decide +kernel

theorem blkA_17 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 17 + k)) = true := by
  decide +kernel

theorem blkA_18 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 18 + k)) = true := by
  decide +kernel

theorem blkA_19 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 19 + k)) = true := by
  decide +kernel

theorem blkA_20 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 20 + k)) = true := by
  decide +kernel

theorem blkA_21 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 21 + k)) = true := by
  decide +kernel

theorem blkA_22 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 22 + k)) = true := by
  decide +kernel

theorem blkA_23 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 23 + k)) = true := by
  decide +kernel

theorem blkA_24 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 24 + k)) = true := by
  decide +kernel

theorem blkA_25 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 25 + k)) = true := by
  decide +kernel

theorem blkA_26 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 26 + k)) = true := by
  decide +kernel

theorem blkA_27 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 27 + k)) = true := by
  decide +kernel

theorem blkA_28 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 28 + k)) = true := by
  decide +kernel

theorem blkA_29 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 29 + k)) = true := by
  decide +kernel

theorem blkA_30 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 30 + k)) = true := by
  decide +kernel

theorem blkA_31 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 31 + k)) = true := by
  decide +kernel

theorem blkA_32 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CA (16 * 32 + k)) = true := by
  decide +kernel

theorem chkA : ∀ i < 521 + 1, chkBase 521 qrm jj sqT invT W CA i = true :=
  all_of_blocks (B := 16) (n := 33) (by norm_num) (by
    intro m hm
    interval_cases m
    exacts [blkA_0, blkA_1, blkA_2, blkA_3, blkA_4, blkA_5, blkA_6, blkA_7, blkA_8, blkA_9, blkA_10, blkA_11, blkA_12, blkA_13, blkA_14, blkA_15, blkA_16, blkA_17, blkA_18, blkA_19, blkA_20, blkA_21, blkA_22, blkA_23, blkA_24, blkA_25, blkA_26, blkA_27, blkA_28, blkA_29, blkA_30, blkA_31, blkA_32])

theorem caseA {a b M e : ℤ} (hab : IsCoprime a b) (hMe : IsCoprime M e) (h1 : -1 * M * M = q1 1 1 a b)
    (h2 : -521 * e * e = q2 1 1 a b) : False := by
  have hidA : (1 : ℤ) * (-1 * M * M - q1 1 1 a b) =
      lin CA.TA M a b * lin CA.SA M a b - 2 * (lin RA M a b * lin RA M a b) := by
    simp only [CA, RA, lin, q1]; ring
  have hTSA : lin CA.TA M a b * lin CA.SA M a b = 2 * (lin RA M a b * lin RA M a b) := by
    rw [sub_eq_zero.mpr h1, mul_zero] at hidA; linear_combination -hidA
  have hidG : (521 : GaussianInt) * ⟨-1 * M * M - q1 1 1 a b, -521 * e * e - q2 1 1 a b⟩ =
      gv CA.TG M e a b * gv CA.SG M e a b - ⟨1, -1⟩ * (gv RGA M e a b * gv RGA M e a b) := by
    apply Zsqrtd.ext <;> simp [CA, RGA, gv, GForm.re, GForm.im, q1, q2] <;> ring
  have hTSG : gv CA.TG M e a b * gv CA.SG M e a b =
      cl_kg (3, true, false, false) * (gv RGA M e a b * gv RGA M e a b) := by
    have hQ : (⟨-1 * M * M - q1 1 1 a b, -521 * e * e - q2 1 1 a b⟩ : GaussianInt) = 0 := by
      rw [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2]; rfl
    rw [hQ, mul_zero] at hidG
    rw [show cl_kg (3, true, false, false) = ⟨1, -1⟩ by decide +kernel]
    linear_combination -hidG
  by_cases hT0 : lin CA.TA M a b = 0
  · -- `T = 0` forces `R = 0`: the point is `±(0, 1)`, where an equation fails
    have hR : lin RA M a b = 0 := by
      rw [hT0, zero_mul] at hTSA
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hTSA.symm).resolve_left (by norm_num))
    simp only [CA, RA, lin] at hT0 hR
    have hl : (1 : ℤ) * a = 0 * b := mul_left_cancel₀ (show (1 : ℤ) ≠ 0 by norm_num)
      (by linear_combination 0 * hT0 - 1 * hR)
    obtain ⟨haa, hbb, hab'⟩ := line_pt hab (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) hl
    have e1 : (-1 : ℤ) * (M * M) = -1 := by
      unfold q1 at h1; linear_combination h1 + haa - hbb - 2 * hab'
    have e2 : (-521 : ℤ) * (e * e) = -1 := by
      unfold q2 at h2; linear_combination h2 + haa - hbb + 2 * hab'
    have := e2
    generalize e * e = X at this
    omega
  obtain ⟨κ, u, v, hκ, hu, hv⟩ := classZ (c := 2) (by decide +kernel) hT0 hTSA
    (cd_genZ (k := 1) (D := 2) hab ⟨521, by norm_num⟩
      ⟨0, 0, -2, by simp only [CA, RA, lin]; ring⟩ ⟨1, 1, 2, by simp only [CA, RA, lin]; ring⟩)
  by_cases hG0 : gv CA.TG M e a b = 0
  · -- `T = 0` forces `R = 0`: four independent linear equations, so `M = e = 0`
    have hR : gv RGA M e a b = 0 := by
      rw [hG0, zero_mul] at hTSG
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hTSG.symm).resolve_left (kg_ne _))
    have e1 := congrArg Zsqrtd.re hG0
    have e2 := congrArg Zsqrtd.im hG0
    have e3 := congrArg Zsqrtd.re hR
    have e4 := congrArg Zsqrtd.im hR
    simp [CA, RGA, gv, GForm.re, GForm.im] at e1 e2 e3 e4
    exact coprime_zero hMe (by linarith) (by linarith)
  obtain ⟨x, γ, δ, hγ, hδ⟩ := classG hG0 hTSG
    (cd_genGk (k := 2) (D := ⟨-542882, 0⟩) hMe ⟨⟨-2, 0⟩, by decide +kernel⟩
      ⟨⟨6252, -2605⟩, ⟨2605, 6252⟩, ⟨-30218, 9378⟩, by apply Zsqrtd.ext <;> simp [CA, RGA, gv, GForm.re, GForm.im] <;> ring⟩
      ⟨⟨0, -521⟩, ⟨-521, 0⟩, ⟨0, 0⟩, by apply Zsqrtd.ext <;> simp [CA, RGA, gv, GForm.re, GForm.im] <;> ring⟩)
  exact no_point2 (p := 521) (qrm := qrm) (j := jj) (C := CA) (by norm_num) (by norm_num) qrMul qrSq sqT_ok invT_ok hj chkA
    (by decide +kernel) hab hMe h1 h2 hu hv hγ hδ (tabA κ hκ x)


/-! ## Case B: `-521·M² = q1(1, 1, a, b)`, `-1·e² = q2(1, 1, a, b)` -/

/-- The data of case B: rational tangent `T·S − 2·R² = 521·Q` (det 542882), Gaussian tangent
`T·S − (1 + -1i)·R² = 521·Q` (det 542882 + 0i), and the 16 allowed patterns. -/
def CB : D2C := ⟨-521, -1, false, (521, 19, 23), (-521, 19, 23), ⟨0, 521, -5, 12, 29, 9⟩, ⟨0, 521, 5, -12, -29, -9⟩,
  522194440736971970281422507497503960548940364096791739207333879905747688189971122402822426253583575083481541799560301263511593320340489714832715535922699458489747500207959898525883181730987096579507803871324755627226397103473229638726391763089548120309091245243595486400018031121623347146876394885905411675171441535431483926302829156684458035178451468256626873651437895286399738977701485212379311994864916598402658897477103635695094663863263715656147393714992826314997131300356493930402031909297614876849531655668351632931434097545600446201646868694859957208179260820329589826694368821388567308649269144689956980666145441516875987903209034026319843703000067972284753403296739917049570185374253102182385566543350219544619908345202433282295895672385107711973406926937117154997604945393055941541881133766226339402776491562446714572365352968395704711734123709949452495863896489307228766476472748125405005691677147294862725953499556056259733939913310952773363929253174775039451824643591653252296727873898171380301359127437052528692510233895675128563363287053042893517522787463594442341434400029293442009375111690759721705138265717209490622975866887007967723706057568915964252586297923857480868703625511547947433810874017610059969036550145⟩

def RB : Int × Int × Int := (0, -21, 2)

def RGB : GForm := ⟨0, 0, -10, -19, -5, 12⟩

theorem tabB : ∀ κ ∈ cl_KL, ∀ x : clCV, ∀ f : Bool,
    (∀ c ∈ pattern 521 qrm jj f κ (cl_red (2 * κ)) (cl_kg x) (cl_kg (cl_redG (3, true, false, false) x)), c < 4) ∧
      bit CB.EM (idx (pattern 521 qrm jj f κ (cl_red (2 * κ)) (cl_kg x) (cl_kg (cl_redG (3, true, false, false) x))) 0) =
        true := by
  decide +kernel

theorem blkB_0 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 0 + k)) = true := by
  decide +kernel

theorem blkB_1 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 1 + k)) = true := by
  decide +kernel

theorem blkB_2 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 2 + k)) = true := by
  decide +kernel

theorem blkB_3 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 3 + k)) = true := by
  decide +kernel

theorem blkB_4 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 4 + k)) = true := by
  decide +kernel

theorem blkB_5 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 5 + k)) = true := by
  decide +kernel

theorem blkB_6 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 6 + k)) = true := by
  decide +kernel

theorem blkB_7 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 7 + k)) = true := by
  decide +kernel

theorem blkB_8 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 8 + k)) = true := by
  decide +kernel

theorem blkB_9 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 9 + k)) = true := by
  decide +kernel

theorem blkB_10 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 10 + k)) = true := by
  decide +kernel

theorem blkB_11 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 11 + k)) = true := by
  decide +kernel

theorem blkB_12 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 12 + k)) = true := by
  decide +kernel

theorem blkB_13 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 13 + k)) = true := by
  decide +kernel

theorem blkB_14 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 14 + k)) = true := by
  decide +kernel

theorem blkB_15 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 15 + k)) = true := by
  decide +kernel

theorem blkB_16 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 16 + k)) = true := by
  decide +kernel

theorem blkB_17 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 17 + k)) = true := by
  decide +kernel

theorem blkB_18 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 18 + k)) = true := by
  decide +kernel

theorem blkB_19 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 19 + k)) = true := by
  decide +kernel

theorem blkB_20 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 20 + k)) = true := by
  decide +kernel

theorem blkB_21 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 21 + k)) = true := by
  decide +kernel

theorem blkB_22 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 22 + k)) = true := by
  decide +kernel

theorem blkB_23 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 23 + k)) = true := by
  decide +kernel

theorem blkB_24 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 24 + k)) = true := by
  decide +kernel

theorem blkB_25 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 25 + k)) = true := by
  decide +kernel

theorem blkB_26 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 26 + k)) = true := by
  decide +kernel

theorem blkB_27 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 27 + k)) = true := by
  decide +kernel

theorem blkB_28 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 28 + k)) = true := by
  decide +kernel

theorem blkB_29 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 29 + k)) = true := by
  decide +kernel

theorem blkB_30 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 30 + k)) = true := by
  decide +kernel

theorem blkB_31 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 31 + k)) = true := by
  decide +kernel

theorem blkB_32 : allBelow 16 (fun k => chkBase 521 qrm jj sqT invT W CB (16 * 32 + k)) = true := by
  decide +kernel

theorem chkB : ∀ i < 521 + 1, chkBase 521 qrm jj sqT invT W CB i = true :=
  all_of_blocks (B := 16) (n := 33) (by norm_num) (by
    intro m hm
    interval_cases m
    exacts [blkB_0, blkB_1, blkB_2, blkB_3, blkB_4, blkB_5, blkB_6, blkB_7, blkB_8, blkB_9, blkB_10, blkB_11, blkB_12, blkB_13, blkB_14, blkB_15, blkB_16, blkB_17, blkB_18, blkB_19, blkB_20, blkB_21, blkB_22, blkB_23, blkB_24, blkB_25, blkB_26, blkB_27, blkB_28, blkB_29, blkB_30, blkB_31, blkB_32])

theorem caseB {a b M e : ℤ} (hab : IsCoprime a b) (hMe : IsCoprime M e) (h1 : -521 * M * M = q1 1 1 a b)
    (h2 : -1 * e * e = q2 1 1 a b) : False := by
  have hidA : (521 : ℤ) * (-521 * M * M - q1 1 1 a b) =
      lin CB.TA M a b * lin CB.SA M a b - 2 * (lin RB M a b * lin RB M a b) := by
    simp only [CB, RB, lin, q1]; ring
  have hTSA : lin CB.TA M a b * lin CB.SA M a b = 2 * (lin RB M a b * lin RB M a b) := by
    rw [sub_eq_zero.mpr h1, mul_zero] at hidA; linear_combination -hidA
  have hidG : (521 : GaussianInt) * ⟨-521 * M * M - q1 1 1 a b, -1 * e * e - q2 1 1 a b⟩ =
      gv CB.TG M e a b * gv CB.SG M e a b - ⟨1, -1⟩ * (gv RGB M e a b * gv RGB M e a b) := by
    apply Zsqrtd.ext <;> simp [CB, RGB, gv, GForm.re, GForm.im, q1, q2] <;> ring
  have hTSG : gv CB.TG M e a b * gv CB.SG M e a b =
      cl_kg (3, true, false, false) * (gv RGB M e a b * gv RGB M e a b) := by
    have hQ : (⟨-521 * M * M - q1 1 1 a b, -1 * e * e - q2 1 1 a b⟩ : GaussianInt) = 0 := by
      rw [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2]; rfl
    rw [hQ, mul_zero] at hidG
    rw [show cl_kg (3, true, false, false) = ⟨1, -1⟩ by decide +kernel]
    linear_combination -hidG
  by_cases hT0 : lin CB.TA M a b = 0
  · -- `T = 0` forces `R = 0`: the point is `±(2, 21)`, where an equation fails
    have hR : lin RB M a b = 0 := by
      rw [hT0, zero_mul] at hTSA
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hTSA.symm).resolve_left (by norm_num))
    simp only [CB, RB, lin] at hT0 hR
    have hl : (21 : ℤ) * a = 2 * b := mul_left_cancel₀ (show (521 : ℤ) ≠ 0 by norm_num)
      (by linear_combination 0 * hT0 - 521 * hR)
    obtain ⟨haa, hbb, hab'⟩ := line_pt hab (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) hl
    have e1 : (-521 : ℤ) * (M * M) = -521 := by
      unfold q1 at h1; linear_combination h1 + haa - hbb - 2 * hab'
    have e2 : (-1 : ℤ) * (e * e) = -353 := by
      unfold q2 at h2; linear_combination h2 + haa - hbb + 2 * hab'
    have hX : e * e = 353 := by
      have := e2
      generalize e * e = X at this ⊢
      omega
    exact not_sq (k := 18) (by norm_num) (by norm_num) (by norm_num) hX
  obtain ⟨κ, u, v, hκ, hu, hv⟩ := classZ (c := 2) (by decide +kernel) hT0 hTSA
    (cd_genZ (k := 2) (D := 542882) hab ⟨2, by norm_num⟩
      ⟨1042, 1042, -23966, by simp only [CB, RB, lin]; ring⟩ ⟨10941, 10941, 19798, by simp only [CB, RB, lin]; ring⟩)
  by_cases hG0 : gv CB.TG M e a b = 0
  · -- `T = 0` forces `R = 0`: four independent linear equations, so `M = e = 0`
    have hR : gv RGB M e a b = 0 := by
      rw [hG0, zero_mul] at hTSG
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hTSG.symm).resolve_left (kg_ne _))
    have e1 := congrArg Zsqrtd.re hG0
    have e2 := congrArg Zsqrtd.im hG0
    have e3 := congrArg Zsqrtd.re hR
    have e4 := congrArg Zsqrtd.im hR
    simp [CB, RGB, gv, GForm.re, GForm.im] at e1 e2 e3 e4
    exact coprime_zero hMe (by linarith) (by linarith)
  obtain ⟨x, γ, δ, hγ, hδ⟩ := classG hG0 hTSG
    (cd_genGk (k := 2) (D := ⟨542882, 0⟩) hMe ⟨⟨2, 0⟩, by decide +kernel⟩
      ⟨⟨0, -521⟩, ⟨0, -521⟩, ⟨0, 0⟩, by apply Zsqrtd.ext <;> simp [CB, RGB, gv, GForm.re, GForm.im] <;> ring⟩
      ⟨⟨6252, 2605⟩, ⟨-6252, -2605⟩, ⟨-9378, 30218⟩, by apply Zsqrtd.ext <;> simp [CB, RGB, gv, GForm.re, GForm.im] <;> ring⟩)
  exact no_point2 (p := 521) (qrm := qrm) (j := jj) (C := CB) (by norm_num) (by norm_num) qrMul qrSq sqT_ok invT_ok hj chkB
    (by decide +kernel) hab hMe h1 h2 hu hv hγ hδ (tabB κ hκ x)


/-! ## Assembly -/

/-- **The class `d = 2`.** `N² = 2·M⁴ + 2·521²·e⁴` has no solution with `M, e` coprime. -/
theorem no_quart_d2 {M e N : ℤ} (hMe : IsCoprime M e)
    (hN : N * N = 2 * (M * M * (M * M)) + 2 * (521 * 521) * (e * e * (e * e))) : False := by
  obtain ⟨a, b, hab, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := reduce2 hMe hN
  · exact caseA hab hMe h1 h2
  · have hpz : Prime (521 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    have hM : (521 : ℤ) ∣ M := by
      have : (521 : ℤ) ∣ M * M := ⟨-q1 1 1 a b, by linear_combination -h1⟩
      exact (hpz.dvd_mul.mp this).elim id id
    obtain ⟨M', rfl⟩ := hM
    have h1' : -521 * M' * M' = q1 1 1 a b :=
      mul_left_cancel₀ (show (521 : ℤ) ≠ 0 by norm_num) (by linear_combination h1)
    have h2' : -1 * e * e = q2 1 1 a b :=
      mul_left_cancel₀ (show (521 : ℤ) ≠ 0 by norm_num) (by linear_combination h2)
    exact caseB hab hMe.of_mul_left_right h1' h2'

end CongruentNumberCurves.RankV2.HardPrimes.P521.D2

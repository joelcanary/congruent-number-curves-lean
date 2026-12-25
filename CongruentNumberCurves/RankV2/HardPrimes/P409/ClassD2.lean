/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.SecondDescent
public import CongruentNumberCurves.RankV2.HardPrimes.CheckD2
public import CongruentNumberCurves.RankV2.HardPrimes.P409.ClassLemma

/-!
# The class `d = 2` of `E′ : Y² = X³ + 4·409²·X` (written by `gen_d2.py`)

`N² = 2·M⁴ + 2·409²·e⁴` has no solution with `M, e` coprime. `reduce` with `(r, s) = (1, 1)` and `m = 409` leaves the
cases A `(t₁, t₂) = (-1, -409)` and B `(-409, -1)`. In each case a rational tangent of `t₁·M² = q1` and a Gaussian
tangent of `t₁·M² + i·t₂·e² = (1 + i)(a + bi)²` give square classes (`classZ`, `classG`); their degenerate points are
excluded by hand, and `CheckD2.no_point2` refutes the rest modulo `409²` with the kernel check `chkBase`.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2.HardPrimes.P409.D2

open CongruentNumberCurves.RankV2.SecondDescent CongruentNumberCurves.RankV2.HardPrimes

/-- The squares modulo `409`. -/
def qrm : Nat := 1310891794381713504106693705494537642025638899746944271237440210341365622869331803727811484296477256813649651520213421102974

theorem qrMul : qrMulOk 409 qrm = true := by decide +kernel

theorem qrSq : qrSqOk 409 qrm = true := by decide +kernel

/-- `jj² ≡ -1 (mod 409²)`, `3 + 20·jj ≡ 0 (mod 409)`. -/
def jj : Int := 124070

theorem hj : (((409 * 409 : Nat)) : Int) ∣ jj * jj + 1 := ⟨92021, by norm_num [jj]⟩

theorem kg_ne : ∀ x : clCV, cl_kg x ≠ 0 := by decide +kernel

/-- The Gaussian value of a form. -/
def gv (F : GForm) (M e a b : Int) : GaussianInt := ⟨F.re M e a b, F.im M e a b⟩

/-- Field width of the tables. -/
def W : Nat := 9

/-- A square root modulo `409` of every nonzero square, in fields of `W` bits. -/
def sqT : Nat := 3448966030240784774702719031047349568030659274742942694719886301854100545629411691422039188825326387162634921162317778438656524346936452531375823122293733211222664714210038020828933209464785546252644799296484421434895444081872814311201989575291041801783627583077833178050266525698252492017681518389209320768957143342675688854429206829915609337593891790447594610213881645424147538421399407463715239582084854889851292032949033381715811622027898911601250906930346820738434675665219709843904655544857129420979721006524042604858036065494257075248049575056718541442691918326990744168376412606451926919273741699561500873362975796418189180641620396293979816526767042844969097435580798934140098949367317217702562901542083364464166346751574894003510040746921894859508088313329287447436869648880052190065141840726775955560735296184868910329491960110174722784229896825445344908695268829769543298617355520153710603503847288257552934897740525009978828399174049915152979606671108773550545828057065148978300047517394122745777749523896772799558272444628730360425562415504563569173286870937609468525741989067397140720533111296

theorem sqT_ok : sqTabOk 409 qrm sqT W = true := by decide +kernel

/-- The inverse modulo `409` of every nonzero residue, in fields of `W` bits. -/
def invT : Nat := 9845294293044606161653084387849487367444292166306921666443370478073471160211796111401579593456138039214512228963596971764621097159702823357566979153808881090118854850567999007896518580651726768121326592769699978706956553308444699383296032041516866111923115630306035160933251141246248029361681232402491075906744502827583512786783777681051835089396992722919408782899032753143790163000002218163437454473116733300340823709154608399027730810553421441325346091295117918998185193958480455844023308801445025664417520661725977253845389864483840990452756960062772595234865300746295614859266626698837668346993944289418557266980842160112489660055547429932419776769100741775212948405051904951534287398665403624133333122600032851802097486399790886575785875601334769717622406251343261182170245584304609952171540230173156096431362014803425216904332743782434146216267838170849855761056971372481626795318235329016144894693344918651222821212196308670598237124065595310839676435348654651509666052431328172212195051741121670236716267478124865482197410903820522403574339224797618183462501792579806801664434275603942915935470617088

theorem invT_ok : invOk 409 invT W = true := by decide +kernel


/-! ## From the 12 cases of `reduce` to two -/

theorem q1_rot (r s a b : Int) : q1 r s b (-a) = -q1 r s a b := by unfold q1; ring

theorem q2_rot (r s a b : Int) : q2 r s b (-a) = -q2 r s a b := by unfold q2; ring

/-- n = 409, d = 2, G = 1, t = 2: no points modulo 2^3. -/
theorem e_case_409_2_G1_t2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 2 * (M * M) = 1 * q1 1 1 a b) (h2 : 818 * (e * e) = 1 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 3) (AU := 4) (AZ := 1) (BA := 5) (BU := 4)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 409, d = 2, G = 1, t = (-2): no points modulo 2^3. -/
theorem e_case_409_2_G1_tm2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-2) * (M * M) = 1 * q1 1 1 a b) (h2 : (-818) * (e * e) = 1 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 3) (AU := 64) (AZ := 1) (BA := 65) (BU := 64)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 409, d = 2, G = 1, t = 4: no points modulo 2^2. -/
theorem e_case_409_2_G1_t4 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 4 * (M * M) = 1 * q1 1 1 a b) (h2 : 1636 * (e * e) = 1 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 1) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 409, d = 2, G = 1, t = (-4): no points modulo 2^2. -/
theorem e_case_409_2_G1_tm4 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-4) * (M * M) = 1 * q1 1 1 a b) (h2 : (-1636) * (e * e) = 1 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 1) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 409, d = 2, G = 409, t = 2: no points modulo 2^3. -/
theorem e_case_409_2_G409_t2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 2 * (M * M) = 409 * q1 1 1 a b) (h2 : 818 * (e * e) = 409 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 3) (AU := 4) (AZ := 1) (BA := 5) (BU := 4)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 409, d = 2, G = 409, t = (-2): no points modulo 2^3. -/
theorem e_case_409_2_G409_tm2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-2) * (M * M) = 409 * q1 1 1 a b) (h2 : (-818) * (e * e) = 409 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 3) (AU := 64) (AZ := 1) (BA := 65) (BU := 64)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 409, d = 2, G = 409, t = 4: no points modulo 2^2. -/
theorem e_case_409_2_G409_t4 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 4 * (M * M) = 409 * q1 1 1 a b) (h2 : 1636 * (e * e) = 409 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 1) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 409, d = 2, G = 409, t = (-4): no points modulo 2^2. -/
theorem e_case_409_2_G409_tm4 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-4) * (M * M) = 409 * q1 1 1 a b) (h2 : (-1636) * (e * e) = 409 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 1) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

theorem reduce2 {M e N : ℤ} (hMe : IsCoprime M e)
    (hN : N * N = 2 * (M * M * (M * M)) + 2 * (409 * 409) * (e * e * (e * e))) :
    ∃ a b : ℤ, IsCoprime a b ∧
      ((-1 * M * M = q1 1 1 a b ∧ -409 * e * e = q2 1 1 a b) ∨
       (-1 * M * M = 409 * q1 1 1 a b ∧ -409 * e * e = 409 * q2 1 1 a b)) := by
  obtain ⟨a, b, G, t, hab, hG, hGm, -, htd, h1, h2⟩ :=
    reduce (r := 1) (s := 1) (m := 409) (N := N) (by norm_num) (by norm_num) hMe
      (by linear_combination hN)
  obtain ⟨hGd, hGe⟩ := pos_divisor_cases (m := 409) hG (by exact_mod_cast hGm) (by norm_num)
  obtain ⟨htd', hte⟩ := divisor_cases (k := 4)
    (by have := htd; norm_num at this ⊢; exact this) (by norm_num)
  rw [show Nat.divisors 409 = {1, 409} from by decide +kernel] at hGd
  rw [show Nat.divisors 4 = {1, 2, 4} from by decide +kernel] at htd'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hGd htd'
  rcases hGd with hx | hx <;> rw [hx] at hGe <;> push_cast at hGe <;> subst hGe <;>
    rcases htd' with hy | hy | hy <;> rw [hy] at hte <;> push_cast at hte <;>
    rcases hte with rfl | rfl
  · exact ⟨b, -a, hab.symm.neg_right, Or.inl ⟨by rw [q1_rot]; linear_combination -h1,
      by rw [q2_rot]; linear_combination -h2⟩⟩
  · exact ⟨a, b, hab, Or.inl ⟨by linear_combination h1, by linear_combination h2⟩⟩
  · exact (e_case_409_2_G1_t2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_409_2_G1_tm2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_409_2_G1_t4 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_409_2_G1_tm4 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact ⟨b, -a, hab.symm.neg_right, Or.inr ⟨by rw [q1_rot]; linear_combination -h1,
      by rw [q2_rot]; linear_combination -h2⟩⟩
  · exact ⟨a, b, hab, Or.inr ⟨by linear_combination h1, by linear_combination h2⟩⟩
  · exact (e_case_409_2_G409_t2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_409_2_G409_tm2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_409_2_G409_t4 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_409_2_G409_tm4 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim


/-! ## Case A: `-1·M² = q1(1, 1, a, b)`, `-409·e² = q2(1, 1, a, b)` -/

/-- The data of case A: rational tangent `T·S − 2·R² = 1·Q` (det 2), Gaussian tangent
`T·S − (-1 + 1i)·R² = 409·Q` (det 0 + 334562i), and the 16 allowed patterns. -/
def CA : D2C := ⟨-1, -409, true, (1, 1, 1), (-1, 1, 1), ⟨4, 5, -409, 0, -9, -21⟩, ⟨-5, 4, 0, 409, 21, -9⟩,
  522194440736971970281422507497503960548940364096791739207333879905747688189971122402822426253583575083481541799560301263511593320340489714832715535922699458489747500207959898525883181730987096579507803871324755627226397103473229638726391763089548120309091245243595486400018031121623347146876394885905411675171441535431483926302829156684458035178451468256626873651437895286399738977701485212379311994864916598402658897477103635695094663863263715656147393714992826314997131300356493930402031909297614876849531655668351632931434097545600446201646868694859957208179260820329589826694368821388567308649269144689956980666145441516875987903209034026319843703000067972284753403296739917049570185374253102182385566543350219544619908345202433282295895672385107711973406926937117154997604945393055941541881133766226339402776491562446714572365352968395704711734123709949452495863896489307228766476472748125405005691677147294862725953499556056259733939913310952773363929253174775039451824643591653252296727873898171380301359127437052528692510233895675128563363287053042893517522787463594442341434400029293442009375111690759721705138265717209490622975866887007967723706057568915964252586297923857480868703625511547947433810874017610059969036550145⟩

def RA : Int × Int × Int := (0, -1, 0)

def RGA : GForm := ⟨6, -15, 0, 0, 5, -4⟩

theorem tabA : ∀ κ ∈ cl_KL, ∀ x : clCV, ∀ f : Bool,
    (∀ c ∈ pattern 409 qrm jj f κ (cl_red (2 * κ)) (cl_kg x) (cl_kg (cl_redG (1, true, false, false) x)), c < 4) ∧
      bit CA.EM (idx (pattern 409 qrm jj f κ (cl_red (2 * κ)) (cl_kg x) (cl_kg (cl_redG (1, true, false, false) x))) 0) =
        true := by
  decide +kernel

theorem blkA_0 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 0 + k)) = true := by
  decide +kernel

theorem blkA_1 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 1 + k)) = true := by
  decide +kernel

theorem blkA_2 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 2 + k)) = true := by
  decide +kernel

theorem blkA_3 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 3 + k)) = true := by
  decide +kernel

theorem blkA_4 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 4 + k)) = true := by
  decide +kernel

theorem blkA_5 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 5 + k)) = true := by
  decide +kernel

theorem blkA_6 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 6 + k)) = true := by
  decide +kernel

theorem blkA_7 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 7 + k)) = true := by
  decide +kernel

theorem blkA_8 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 8 + k)) = true := by
  decide +kernel

theorem blkA_9 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 9 + k)) = true := by
  decide +kernel

theorem blkA_10 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 10 + k)) = true := by
  decide +kernel

theorem blkA_11 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 11 + k)) = true := by
  decide +kernel

theorem blkA_12 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 12 + k)) = true := by
  decide +kernel

theorem blkA_13 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 13 + k)) = true := by
  decide +kernel

theorem blkA_14 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 14 + k)) = true := by
  decide +kernel

theorem blkA_15 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 15 + k)) = true := by
  decide +kernel

theorem blkA_16 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 16 + k)) = true := by
  decide +kernel

theorem blkA_17 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 17 + k)) = true := by
  decide +kernel

theorem blkA_18 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 18 + k)) = true := by
  decide +kernel

theorem blkA_19 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 19 + k)) = true := by
  decide +kernel

theorem blkA_20 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 20 + k)) = true := by
  decide +kernel

theorem blkA_21 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 21 + k)) = true := by
  decide +kernel

theorem blkA_22 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 22 + k)) = true := by
  decide +kernel

theorem blkA_23 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 23 + k)) = true := by
  decide +kernel

theorem blkA_24 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 24 + k)) = true := by
  decide +kernel

theorem blkA_25 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CA (16 * 25 + k)) = true := by
  decide +kernel

theorem chkA : ∀ i < 409 + 1, chkBase 409 qrm jj sqT invT W CA i = true :=
  all_of_blocks (B := 16) (n := 26) (by norm_num) (by
    intro m hm
    interval_cases m
    exacts [blkA_0, blkA_1, blkA_2, blkA_3, blkA_4, blkA_5, blkA_6, blkA_7, blkA_8, blkA_9, blkA_10, blkA_11, blkA_12, blkA_13, blkA_14, blkA_15, blkA_16, blkA_17, blkA_18, blkA_19, blkA_20, blkA_21, blkA_22, blkA_23, blkA_24, blkA_25])

theorem caseA {a b M e : ℤ} (hab : IsCoprime a b) (hMe : IsCoprime M e) (h1 : -1 * M * M = q1 1 1 a b)
    (h2 : -409 * e * e = q2 1 1 a b) : False := by
  have hidA : (1 : ℤ) * (-1 * M * M - q1 1 1 a b) =
      lin CA.TA M a b * lin CA.SA M a b - 2 * (lin RA M a b * lin RA M a b) := by
    simp only [CA, RA, lin, q1]; ring
  have hTSA : lin CA.TA M a b * lin CA.SA M a b = 2 * (lin RA M a b * lin RA M a b) := by
    rw [sub_eq_zero.mpr h1, mul_zero] at hidA; linear_combination -hidA
  have hidG : (409 : GaussianInt) * ⟨-1 * M * M - q1 1 1 a b, -409 * e * e - q2 1 1 a b⟩ =
      gv CA.TG M e a b * gv CA.SG M e a b - ⟨-1, 1⟩ * (gv RGA M e a b * gv RGA M e a b) := by
    apply Zsqrtd.ext <;> simp [CA, RGA, gv, GForm.re, GForm.im, q1, q2] <;> ring
  have hTSG : gv CA.TG M e a b * gv CA.SG M e a b =
      cl_kg (1, true, false, false) * (gv RGA M e a b * gv RGA M e a b) := by
    have hQ : (⟨-1 * M * M - q1 1 1 a b, -409 * e * e - q2 1 1 a b⟩ : GaussianInt) = 0 := by
      rw [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2]; rfl
    rw [hQ, mul_zero] at hidG
    rw [show cl_kg (1, true, false, false) = ⟨-1, 1⟩ by decide +kernel]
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
    have e2 : (-409 : ℤ) * (e * e) = -1 := by
      unfold q2 at h2; linear_combination h2 + haa - hbb + 2 * hab'
    have := e2
    generalize e * e = X at this
    omega
  obtain ⟨κ, u, v, hκ, hu, hv⟩ := classZ (c := 2) (by decide +kernel) hT0 hTSA
    (cd_genZ (k := 1) (D := 2) hab ⟨409, by norm_num⟩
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
    (cd_genGk (k := 2) (D := ⟨0, 334562⟩) hMe ⟨⟨0, -2⟩, by decide +kernel⟩
      ⟨⟨1636, 2045⟩, ⟨2045, -1636⟩, ⟨-17178, 7362⟩, by apply Zsqrtd.ext <;> simp [CA, RGA, gv, GForm.re, GForm.im] <;> ring⟩
      ⟨⟨0, -409⟩, ⟨409, 0⟩, ⟨0, 0⟩, by apply Zsqrtd.ext <;> simp [CA, RGA, gv, GForm.re, GForm.im] <;> ring⟩)
  exact no_point2 (p := 409) (qrm := qrm) (j := jj) (C := CA) (by norm_num) (by norm_num) qrMul qrSq sqT_ok invT_ok hj chkA
    (by decide +kernel) hab hMe h1 h2 hu hv hγ hδ (tabA κ hκ x)


/-! ## Case B: `-409·M² = q1(1, 1, a, b)`, `-1·e² = q2(1, 1, a, b)` -/

/-- The data of case B: rational tangent `T·S − 2·R² = 409·Q` (det 334562), Gaussian tangent
`T·S − (1 + -1i)·R² = 409·Q` (det 334562 + 0i), and the 16 allowed patterns. -/
def CB : D2C := ⟨-409, -1, false, (409, 13, 21), (-409, 13, 21), ⟨-409, 0, 4, -5, -9, 21⟩, ⟨409, 0, 4, -5, -9, 21⟩,
  522194440736971970281422507497503960548940364096791739207333879905747688189971122402822426253583575083481541799560301263511593320340489714832715535922699458489747500207959898525883181730987096579507803871324755627226397103473229638726391763089548120309091245243595486400018031121623347146876394885905411675171441535431483926302829156684458035178451468256626873651437895286399738977701485212379311994864916598402658897477103635695094663863263715656147393714992826314997131300356493930402031909297614876849531655668351632931434097545600446201646868694859957208179260820329589826694368821388567308649269144689956980666145441516875987903209034026319843703000067972284753403296739917049570185374253102182385566543350219544619908345202433282295895672385107711973406926937117154997604945393055941541881133766226339402776491562446714572365352968395704711734123709949452495863896489307228766476472748125405005691677147294862725953499556056259733939913310952773363929253174775039451824643591653252296727873898171380301359127437052528692510233895675128563363287053042893517522787463594442341434400029293442009375111690759721705138265717209490622975866887007967723706057568915964252586297923857480868703625511547947433810874017610059969036550145⟩

def RB : Int × Int × Int := (0, -17, 4)

def RGB : GForm := ⟨0, 0, -6, -15, -5, -4⟩

theorem tabB : ∀ κ ∈ cl_KL, ∀ x : clCV, ∀ f : Bool,
    (∀ c ∈ pattern 409 qrm jj f κ (cl_red (2 * κ)) (cl_kg x) (cl_kg (cl_redG (3, true, false, false) x)), c < 4) ∧
      bit CB.EM (idx (pattern 409 qrm jj f κ (cl_red (2 * κ)) (cl_kg x) (cl_kg (cl_redG (3, true, false, false) x))) 0) =
        true := by
  decide +kernel

theorem blkB_0 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 0 + k)) = true := by
  decide +kernel

theorem blkB_1 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 1 + k)) = true := by
  decide +kernel

theorem blkB_2 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 2 + k)) = true := by
  decide +kernel

theorem blkB_3 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 3 + k)) = true := by
  decide +kernel

theorem blkB_4 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 4 + k)) = true := by
  decide +kernel

theorem blkB_5 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 5 + k)) = true := by
  decide +kernel

theorem blkB_6 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 6 + k)) = true := by
  decide +kernel

theorem blkB_7 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 7 + k)) = true := by
  decide +kernel

theorem blkB_8 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 8 + k)) = true := by
  decide +kernel

theorem blkB_9 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 9 + k)) = true := by
  decide +kernel

theorem blkB_10 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 10 + k)) = true := by
  decide +kernel

theorem blkB_11 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 11 + k)) = true := by
  decide +kernel

theorem blkB_12 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 12 + k)) = true := by
  decide +kernel

theorem blkB_13 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 13 + k)) = true := by
  decide +kernel

theorem blkB_14 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 14 + k)) = true := by
  decide +kernel

theorem blkB_15 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 15 + k)) = true := by
  decide +kernel

theorem blkB_16 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 16 + k)) = true := by
  decide +kernel

theorem blkB_17 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 17 + k)) = true := by
  decide +kernel

theorem blkB_18 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 18 + k)) = true := by
  decide +kernel

theorem blkB_19 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 19 + k)) = true := by
  decide +kernel

theorem blkB_20 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 20 + k)) = true := by
  decide +kernel

theorem blkB_21 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 21 + k)) = true := by
  decide +kernel

theorem blkB_22 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 22 + k)) = true := by
  decide +kernel

theorem blkB_23 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 23 + k)) = true := by
  decide +kernel

theorem blkB_24 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 24 + k)) = true := by
  decide +kernel

theorem blkB_25 : allBelow 16 (fun k => chkBase 409 qrm jj sqT invT W CB (16 * 25 + k)) = true := by
  decide +kernel

theorem chkB : ∀ i < 409 + 1, chkBase 409 qrm jj sqT invT W CB i = true :=
  all_of_blocks (B := 16) (n := 26) (by norm_num) (by
    intro m hm
    interval_cases m
    exacts [blkB_0, blkB_1, blkB_2, blkB_3, blkB_4, blkB_5, blkB_6, blkB_7, blkB_8, blkB_9, blkB_10, blkB_11, blkB_12, blkB_13, blkB_14, blkB_15, blkB_16, blkB_17, blkB_18, blkB_19, blkB_20, blkB_21, blkB_22, blkB_23, blkB_24, blkB_25])

theorem caseB {a b M e : ℤ} (hab : IsCoprime a b) (hMe : IsCoprime M e) (h1 : -409 * M * M = q1 1 1 a b)
    (h2 : -1 * e * e = q2 1 1 a b) : False := by
  have hidA : (409 : ℤ) * (-409 * M * M - q1 1 1 a b) =
      lin CB.TA M a b * lin CB.SA M a b - 2 * (lin RB M a b * lin RB M a b) := by
    simp only [CB, RB, lin, q1]; ring
  have hTSA : lin CB.TA M a b * lin CB.SA M a b = 2 * (lin RB M a b * lin RB M a b) := by
    rw [sub_eq_zero.mpr h1, mul_zero] at hidA; linear_combination -hidA
  have hidG : (409 : GaussianInt) * ⟨-409 * M * M - q1 1 1 a b, -1 * e * e - q2 1 1 a b⟩ =
      gv CB.TG M e a b * gv CB.SG M e a b - ⟨1, -1⟩ * (gv RGB M e a b * gv RGB M e a b) := by
    apply Zsqrtd.ext <;> simp [CB, RGB, gv, GForm.re, GForm.im, q1, q2] <;> ring
  have hTSG : gv CB.TG M e a b * gv CB.SG M e a b =
      cl_kg (3, true, false, false) * (gv RGB M e a b * gv RGB M e a b) := by
    have hQ : (⟨-409 * M * M - q1 1 1 a b, -1 * e * e - q2 1 1 a b⟩ : GaussianInt) = 0 := by
      rw [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2]; rfl
    rw [hQ, mul_zero] at hidG
    rw [show cl_kg (3, true, false, false) = ⟨1, -1⟩ by decide +kernel]
    linear_combination -hidG
  by_cases hT0 : lin CB.TA M a b = 0
  · -- `T = 0` forces `R = 0`: the point is `±(4, 17)`, where an equation fails
    have hR : lin RB M a b = 0 := by
      rw [hT0, zero_mul] at hTSA
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hTSA.symm).resolve_left (by norm_num))
    simp only [CB, RB, lin] at hT0 hR
    have hl : (17 : ℤ) * a = 4 * b := mul_left_cancel₀ (show (409 : ℤ) ≠ 0 by norm_num)
      (by linear_combination 0 * hT0 - 409 * hR)
    obtain ⟨haa, hbb, hab'⟩ := line_pt hab (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) hl
    have e1 : (-409 : ℤ) * (M * M) = -409 := by
      unfold q1 at h1; linear_combination h1 + haa - hbb - 2 * hab'
    have e2 : (-1 : ℤ) * (e * e) = -137 := by
      unfold q2 at h2; linear_combination h2 + haa - hbb + 2 * hab'
    have hX : e * e = 137 := by
      have := e2
      generalize e * e = X at this ⊢
      omega
    exact not_sq (k := 11) (by norm_num) (by norm_num) (by norm_num) hX
  obtain ⟨κ, u, v, hκ, hu, hv⟩ := classZ (c := 2) (by decide +kernel) hT0 hTSA
    (cd_genZ (k := 2) (D := 334562) hab ⟨2, by norm_num⟩
      ⟨1636, 1636, -17178, by simp only [CB, RB, lin]; ring⟩ ⟨6953, 6953, 10634, by simp only [CB, RB, lin]; ring⟩)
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
    (cd_genGk (k := 2) (D := ⟨334562, 0⟩) hMe ⟨⟨2, 0⟩, by decide +kernel⟩
      ⟨⟨-409, 0⟩, ⟨409, 0⟩, ⟨0, 0⟩, by apply Zsqrtd.ext <;> simp [CB, RGB, gv, GForm.re, GForm.im] <;> ring⟩
      ⟨⟨2045, 1636⟩, ⟨2045, 1636⟩, ⟨-7362, 17178⟩, by apply Zsqrtd.ext <;> simp [CB, RGB, gv, GForm.re, GForm.im] <;> ring⟩)
  exact no_point2 (p := 409) (qrm := qrm) (j := jj) (C := CB) (by norm_num) (by norm_num) qrMul qrSq sqT_ok invT_ok hj chkB
    (by decide +kernel) hab hMe h1 h2 hu hv hγ hδ (tabB κ hκ x)


/-! ## Assembly -/

/-- **The class `d = 2`.** `N² = 2·M⁴ + 2·409²·e⁴` has no solution with `M, e` coprime. -/
theorem no_quart_d2 {M e N : ℤ} (hMe : IsCoprime M e)
    (hN : N * N = 2 * (M * M * (M * M)) + 2 * (409 * 409) * (e * e * (e * e))) : False := by
  obtain ⟨a, b, hab, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := reduce2 hMe hN
  · exact caseA hab hMe h1 h2
  · have hpz : Prime (409 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    have hM : (409 : ℤ) ∣ M := by
      have : (409 : ℤ) ∣ M * M := ⟨-q1 1 1 a b, by linear_combination -h1⟩
      exact (hpz.dvd_mul.mp this).elim id id
    obtain ⟨M', rfl⟩ := hM
    have h1' : -409 * M' * M' = q1 1 1 a b :=
      mul_left_cancel₀ (show (409 : ℤ) ≠ 0 by norm_num) (by linear_combination h1)
    have h2' : -1 * e * e = q2 1 1 a b :=
      mul_left_cancel₀ (show (409 : ℤ) ≠ 0 by norm_num) (by linear_combination h2)
    exact caseB hab hMe.of_mul_left_right h1' h2'

end CongruentNumberCurves.RankV2.HardPrimes.P409.D2

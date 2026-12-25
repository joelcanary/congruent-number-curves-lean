/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.SecondDescent
public import CongruentNumberCurves.RankV2.HardPrimes.CheckD2
public import CongruentNumberCurves.RankV2.HardPrimes.P577.ClassLemma

/-!
# The class `d = 2` of `E′ : Y² = X³ + 4·577²·X` (written by `gen_d2.py`)

`N² = 2·M⁴ + 2·577²·e⁴` has no solution with `M, e` coprime. `reduce` with `(r, s) = (1, 1)` and `m = 577` leaves the
cases A `(t₁, t₂) = (-1, -577)` and B `(-577, -1)`. In each case a rational tangent of `t₁·M² = q1` and a Gaussian
tangent of `t₁·M² + i·t₂·e² = (1 + i)(a + bi)²` give square classes (`classZ`, `classG`); their degenerate points are
excluded by hand, and `CheckD2.no_point2` refutes the rest modulo `577²` with the kernel check `chkBase`.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2.HardPrimes.P577.D2

open CongruentNumberCurves.RankV2.SecondDescent CongruentNumberCurves.RankV2.HardPrimes

/-- The squares modulo `577`. -/
def qrm : Nat := 474748658973694026138411130452114725632085280974599609630601646620370205379453795204938022252352132329150415640472733268152774666160769923506288746285575733208674138248387422

theorem qrMul : qrMulOk 577 qrm = true := by decide +kernel

theorem qrSq : qrSqOk 577 qrm = true := by decide +kernel

/-- `jj² ≡ -1 (mod 577²)`, `1 + 24·jj ≡ 0 (mod 577)`. -/
def jj : Int := 6948

theorem hj : (((577 * 577 : Nat)) : Int) ∣ jj * jj + 1 := ⟨145, by norm_num [jj]⟩

theorem kg_ne : ∀ x : clCV, cl_kg x ≠ 0 := by decide +kernel

/-- The Gaussian value of a form. -/
def gv (F : GForm) (M e a b : Int) : GaussianInt := ⟨F.re M e a b, F.im M e a b⟩

/-- Field width of the tables. -/
def W : Nat := 10

/-- A square root modulo `577` of every nonzero square, in fields of `W` bits. -/
def sqT : Nat := 20758306107481384690555407024426662890010749089631733838716235897088250327240111105769302217435807950757684331314084649465301306718697063066859871023114681821727655609043764336512533841969011300092652115111494847841055591355398909270737119277688731113960823241952546729069440078285019569116761117764904103762393702796382391550901561622918065420486369213100971172328058181712084202438134768102639492186739252122948985622466426873193665184330758564082649181630928078436687618194027086395964466757902545695878726909082528021194612172671341455832506738660415982061620475326495937887875365022131438958915148425826006256512364390939560237141591132402063737780739229045798264306247363388991164549843094374694433950474050285756862608659521382293125379257266992715837953058047377226807978150429734438759407747646390026978520841245975878295183326075303631998567900858157262028429213965765677620211052714606369152680371335166422819334258987499319554356695049583078747086850325342014450189913959357931498745063186087561030866144523975074957089345421706101481082892168710058420832672224995163963328632948885535726365493305106687717866025897411957887714635062738874967542380993160429266023526893209627618948669458229385515163231070941672668226989685286422626960357605121104415904547194082547372109747998098413695823094998484931831243231900443359246266826396126501744254364212818302775560321295199811069588173399158922133993781686401128894652947443124643559809575830797296384127948212790800774111419927397327622813765749343549388563356018628781763064552091876408466551162412450125921983299128898381115061239974831905871016051011606847499859392369994232949769586307315697291837602151281541898624220427651163418618044623838704454489385263900591143257088

theorem sqT_ok : sqTabOk 577 qrm sqT W = true := by decide +kernel

/-- The inverse modulo `577` of every nonzero residue, in fields of `W` bits. -/
def invT : Nat := 493639214012051935160456993372960297217707021937145580711178226708484665064278151429859007677609440296865594880107291424405872337270005617802790284423135042546623289956671468264339476495134374077009258068451568828854452309833223772128721289250780308773116698273435936775587655156451326739315842705507104564678183582746419752819152581748884730737165404580800295558988907260834712096857572853630258344834776483917673691159616647371411462841371597822452744970006545163564350939560602908495003609592412408696173417707401724772986564441783526073744606756046711626018841297303235301459714985479953970235407510852805090769613818147476895231751546568826829915874256539662904213968782174569303500589168184713509074138943926376329987190228892375996861918773545993582773952108525590928039922103785994856320719337936623050320959678289824503170041627094026921021141471733682835102910529512437251668636490866195207828562205810915997901589783606323449868005999430894715389019102666825015911466256181958298843988166872829264849923822338305520724152767856485451520963004776960220004940405491935266092926691608421580056822020741986840178463045325467262243105356490766371074752053275881736528234058057189704057707926247779685816850684513194616618317603359051990999625239011380181403955948666787133998558902930542019140043807816605391582237221407196356787596188028876358946917037184121263727768346297361073774268795527338969677463460557760853232733175935586382517027112418928717032478771919187054898243535438004931410177423890837017502861476404444531239872052443685498330458644265667764196780381665307211987351651356523611161088019091093109311336776852309808757156964218075944701554531379972546623128570106681493099097549646320917204192059205276821363885056

theorem invT_ok : invOk 577 invT W = true := by decide +kernel


/-! ## From the 12 cases of `reduce` to two -/

theorem q1_rot (r s a b : Int) : q1 r s b (-a) = -q1 r s a b := by unfold q1; ring

theorem q2_rot (r s a b : Int) : q2 r s b (-a) = -q2 r s a b := by unfold q2; ring

/-- n = 577, d = 2, G = 1, t = 2: no points modulo 2^3. -/
theorem e_case_577_2_G1_t2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 2 * (M * M) = 1 * q1 1 1 a b) (h2 : 1154 * (e * e) = 1 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 3) (AU := 4) (AZ := 1) (BA := 5) (BU := 4)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 577, d = 2, G = 1, t = (-2): no points modulo 2^3. -/
theorem e_case_577_2_G1_tm2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-2) * (M * M) = 1 * q1 1 1 a b) (h2 : (-1154) * (e * e) = 1 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 3) (AU := 64) (AZ := 1) (BA := 65) (BU := 64)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 577, d = 2, G = 1, t = 4: no points modulo 2^2. -/
theorem e_case_577_2_G1_t4 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 4 * (M * M) = 1 * q1 1 1 a b) (h2 : 2308 * (e * e) = 1 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 1) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 577, d = 2, G = 1, t = (-4): no points modulo 2^2. -/
theorem e_case_577_2_G1_tm4 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-4) * (M * M) = 1 * q1 1 1 a b) (h2 : (-2308) * (e * e) = 1 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 1) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 577, d = 2, G = 577, t = 2: no points modulo 2^3. -/
theorem e_case_577_2_G577_t2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 2 * (M * M) = 577 * q1 1 1 a b) (h2 : 1154 * (e * e) = 577 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 3) (AU := 4) (AZ := 1) (BA := 5) (BU := 4)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 577, d = 2, G = 577, t = (-2): no points modulo 2^3. -/
theorem e_case_577_2_G577_tm2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-2) * (M * M) = 577 * q1 1 1 a b) (h2 : (-1154) * (e * e) = 577 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 3) (AU := 64) (AZ := 1) (BA := 65) (BU := 64)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 577, d = 2, G = 577, t = 4: no points modulo 2^2. -/
theorem e_case_577_2_G577_t4 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 4 * (M * M) = 577 * q1 1 1 a b) (h2 : 2308 * (e * e) = 577 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 1) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 577, d = 2, G = 577, t = (-4): no points modulo 2^2. -/
theorem e_case_577_2_G577_tm4 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-4) * (M * M) = 577 * q1 1 1 a b) (h2 : (-2308) * (e * e) = 577 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 1) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

theorem reduce2 {M e N : ℤ} (hMe : IsCoprime M e)
    (hN : N * N = 2 * (M * M * (M * M)) + 2 * (577 * 577) * (e * e * (e * e))) :
    ∃ a b : ℤ, IsCoprime a b ∧
      ((-1 * M * M = q1 1 1 a b ∧ -577 * e * e = q2 1 1 a b) ∨
       (-1 * M * M = 577 * q1 1 1 a b ∧ -577 * e * e = 577 * q2 1 1 a b)) := by
  obtain ⟨a, b, G, t, hab, hG, hGm, -, htd, h1, h2⟩ :=
    reduce (r := 1) (s := 1) (m := 577) (N := N) (by norm_num) (by norm_num) hMe
      (by linear_combination hN)
  obtain ⟨hGd, hGe⟩ := pos_divisor_cases (m := 577) hG (by exact_mod_cast hGm) (by norm_num)
  obtain ⟨htd', hte⟩ := divisor_cases (k := 4)
    (by have := htd; norm_num at this ⊢; exact this) (by norm_num)
  rw [show Nat.divisors 577 = {1, 577} from by decide +kernel] at hGd
  rw [show Nat.divisors 4 = {1, 2, 4} from by decide +kernel] at htd'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hGd htd'
  rcases hGd with hx | hx <;> rw [hx] at hGe <;> push_cast at hGe <;> subst hGe <;>
    rcases htd' with hy | hy | hy <;> rw [hy] at hte <;> push_cast at hte <;>
    rcases hte with rfl | rfl
  · exact ⟨b, -a, hab.symm.neg_right, Or.inl ⟨by rw [q1_rot]; linear_combination -h1,
      by rw [q2_rot]; linear_combination -h2⟩⟩
  · exact ⟨a, b, hab, Or.inl ⟨by linear_combination h1, by linear_combination h2⟩⟩
  · exact (e_case_577_2_G1_t2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_577_2_G1_tm2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_577_2_G1_t4 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_577_2_G1_tm4 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact ⟨b, -a, hab.symm.neg_right, Or.inr ⟨by rw [q1_rot]; linear_combination -h1,
      by rw [q2_rot]; linear_combination -h2⟩⟩
  · exact ⟨a, b, hab, Or.inr ⟨by linear_combination h1, by linear_combination h2⟩⟩
  · exact (e_case_577_2_G577_t2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_577_2_G577_tm2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_577_2_G577_t4 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_577_2_G577_tm4 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim


/-! ## Case A: `-1·M² = q1(1, 1, a, b)`, `-577·e² = q2(1, 1, a, b)` -/

/-- The data of case A: rational tangent `T·S − 2·R² = 1·Q` (det 2), Gaussian tangent
`T·S − (1 + -1i)·R² = 577·Q` (det -665858 + 0i), and the 16 allowed patterns. -/
def CA : D2C := ⟨-1, -577, true, (1, 1, 1), (-1, 1, 1), ⟨-3, -4, 0, 577, -27, 11⟩, ⟨-4, 3, -577, 0, 11, 27⟩,
  522194440736971970281422507497503960548940364096791739207333879905747688189971122402822426253583575083481541799560301263511593320340489714832715535922699458489747500207959898525883181730987096579507803871324755627226397103473229638726391763089548120309091245243595486400018031121623347146876394885905411675171441535431483926302829156684458035178451468256626873651437895286399738977701485212379311994864916598402658897477103635695094663863263715656147393714992826314997131300356493930402031909297614876849531655668351632931434097545600446201646868694859957208179260820329589826694368821388567308649269144689956980666145441516875987903209034026319843703000067972284753403296739917049570185374253102182385566543350219544619908345202433282295895672385107711973406926937117154997604945393055941541881133766226339402776491562446714572365352968395704711734123709949452495863896489307228766476472748125405005691677147294862725953499556056259733939913310952773363929253174775039451824643591653252296727873898171380301359127437052528692510233895675128563363287053042893517522787463594442341434400029293442009375111690759721705138265717209490622975866887007967723706057568915964252586297923857480868703625511547947433810874017610059969036550145⟩

def RA : Int × Int × Int := (0, -1, 0)

def RGA : GForm := ⟨19, 8, 0, 0, 4, -3⟩

theorem tabA : ∀ κ ∈ cl_KL, ∀ x : clCV, ∀ f : Bool,
    (∀ c ∈ pattern 577 qrm jj f κ (cl_red (2 * κ)) (cl_kg x) (cl_kg (cl_redG (3, true, false, false) x)), c < 4) ∧
      bit CA.EM (idx (pattern 577 qrm jj f κ (cl_red (2 * κ)) (cl_kg x) (cl_kg (cl_redG (3, true, false, false) x))) 0) =
        true := by
  decide +kernel

theorem blkA_0 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 0 + k)) = true := by
  decide +kernel

theorem blkA_1 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 1 + k)) = true := by
  decide +kernel

theorem blkA_2 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 2 + k)) = true := by
  decide +kernel

theorem blkA_3 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 3 + k)) = true := by
  decide +kernel

theorem blkA_4 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 4 + k)) = true := by
  decide +kernel

theorem blkA_5 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 5 + k)) = true := by
  decide +kernel

theorem blkA_6 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 6 + k)) = true := by
  decide +kernel

theorem blkA_7 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 7 + k)) = true := by
  decide +kernel

theorem blkA_8 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 8 + k)) = true := by
  decide +kernel

theorem blkA_9 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 9 + k)) = true := by
  decide +kernel

theorem blkA_10 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 10 + k)) = true := by
  decide +kernel

theorem blkA_11 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 11 + k)) = true := by
  decide +kernel

theorem blkA_12 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 12 + k)) = true := by
  decide +kernel

theorem blkA_13 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 13 + k)) = true := by
  decide +kernel

theorem blkA_14 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 14 + k)) = true := by
  decide +kernel

theorem blkA_15 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 15 + k)) = true := by
  decide +kernel

theorem blkA_16 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 16 + k)) = true := by
  decide +kernel

theorem blkA_17 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 17 + k)) = true := by
  decide +kernel

theorem blkA_18 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 18 + k)) = true := by
  decide +kernel

theorem blkA_19 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 19 + k)) = true := by
  decide +kernel

theorem blkA_20 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 20 + k)) = true := by
  decide +kernel

theorem blkA_21 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 21 + k)) = true := by
  decide +kernel

theorem blkA_22 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 22 + k)) = true := by
  decide +kernel

theorem blkA_23 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 23 + k)) = true := by
  decide +kernel

theorem blkA_24 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 24 + k)) = true := by
  decide +kernel

theorem blkA_25 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 25 + k)) = true := by
  decide +kernel

theorem blkA_26 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 26 + k)) = true := by
  decide +kernel

theorem blkA_27 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 27 + k)) = true := by
  decide +kernel

theorem blkA_28 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 28 + k)) = true := by
  decide +kernel

theorem blkA_29 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 29 + k)) = true := by
  decide +kernel

theorem blkA_30 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 30 + k)) = true := by
  decide +kernel

theorem blkA_31 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 31 + k)) = true := by
  decide +kernel

theorem blkA_32 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 32 + k)) = true := by
  decide +kernel

theorem blkA_33 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 33 + k)) = true := by
  decide +kernel

theorem blkA_34 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 34 + k)) = true := by
  decide +kernel

theorem blkA_35 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 35 + k)) = true := by
  decide +kernel

theorem blkA_36 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CA (16 * 36 + k)) = true := by
  decide +kernel

theorem chkA : ∀ i < 577 + 1, chkBase 577 qrm jj sqT invT W CA i = true :=
  all_of_blocks (B := 16) (n := 37) (by norm_num) (by
    intro m hm
    interval_cases m
    exacts [blkA_0, blkA_1, blkA_2, blkA_3, blkA_4, blkA_5, blkA_6, blkA_7, blkA_8, blkA_9, blkA_10, blkA_11, blkA_12, blkA_13, blkA_14, blkA_15, blkA_16, blkA_17, blkA_18, blkA_19, blkA_20, blkA_21, blkA_22, blkA_23, blkA_24, blkA_25, blkA_26, blkA_27, blkA_28, blkA_29, blkA_30, blkA_31, blkA_32, blkA_33, blkA_34, blkA_35, blkA_36])

theorem caseA {a b M e : ℤ} (hab : IsCoprime a b) (hMe : IsCoprime M e) (h1 : -1 * M * M = q1 1 1 a b)
    (h2 : -577 * e * e = q2 1 1 a b) : False := by
  have hidA : (1 : ℤ) * (-1 * M * M - q1 1 1 a b) =
      lin CA.TA M a b * lin CA.SA M a b - 2 * (lin RA M a b * lin RA M a b) := by
    simp only [CA, RA, lin, q1]; ring
  have hTSA : lin CA.TA M a b * lin CA.SA M a b = 2 * (lin RA M a b * lin RA M a b) := by
    rw [sub_eq_zero.mpr h1, mul_zero] at hidA; linear_combination -hidA
  have hidG : (577 : GaussianInt) * ⟨-1 * M * M - q1 1 1 a b, -577 * e * e - q2 1 1 a b⟩ =
      gv CA.TG M e a b * gv CA.SG M e a b - ⟨1, -1⟩ * (gv RGA M e a b * gv RGA M e a b) := by
    apply Zsqrtd.ext <;> simp [CA, RGA, gv, GForm.re, GForm.im, q1, q2] <;> ring
  have hTSG : gv CA.TG M e a b * gv CA.SG M e a b =
      cl_kg (3, true, false, false) * (gv RGA M e a b * gv RGA M e a b) := by
    have hQ : (⟨-1 * M * M - q1 1 1 a b, -577 * e * e - q2 1 1 a b⟩ : GaussianInt) = 0 := by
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
    have e2 : (-577 : ℤ) * (e * e) = -1 := by
      unfold q2 at h2; linear_combination h2 + haa - hbb + 2 * hab'
    have := e2
    generalize e * e = X at this
    omega
  obtain ⟨κ, u, v, hκ, hu, hv⟩ := classZ (c := 2) (by decide +kernel) hT0 hTSA
    (cd_genZ (k := 1) (D := 2) hab ⟨577, by norm_num⟩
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
    (cd_genGk (k := 2) (D := ⟨-665858, 0⟩) hMe ⟨⟨-2, 0⟩, by decide +kernel⟩
      ⟨⟨-2308, 1731⟩, ⟨-1731, -2308⟩, ⟨-31158, 12694⟩, by apply Zsqrtd.ext <;> simp [CA, RGA, gv, GForm.re, GForm.im] <;> ring⟩
      ⟨⟨0, 577⟩, ⟨577, 0⟩, ⟨0, 0⟩, by apply Zsqrtd.ext <;> simp [CA, RGA, gv, GForm.re, GForm.im] <;> ring⟩)
  exact no_point2 (p := 577) (qrm := qrm) (j := jj) (C := CA) (by norm_num) (by norm_num) qrMul qrSq sqT_ok invT_ok hj chkA
    (by decide +kernel) hab hMe h1 h2 hu hv hγ hδ (tabA κ hκ x)


/-! ## Case B: `-577·M² = q1(1, 1, a, b)`, `-1·e² = q2(1, 1, a, b)` -/

/-- The data of case B: rational tangent `T·S − 2·R² = 577·Q` (det 665858), Gaussian tangent
`T·S − (1 + -1i)·R² = 577·Q` (det 665858 + 0i), and the 16 allowed patterns. -/
def CB : D2C := ⟨-577, -1, false, (577, 1, 33), (-577, 1, 33), ⟨0, 577, -3, 4, 27, 11⟩, ⟨0, 577, 3, -4, -27, -11⟩,
  522194440736971970281422507497503960548940364096791739207333879905747688189971122402822426253583575083481541799560301263511593320340489714832715535922699458489747500207959898525883181730987096579507803871324755627226397103473229638726391763089548120309091245243595486400018031121623347146876394885905411675171441535431483926302829156684458035178451468256626873651437895286399738977701485212379311994864916598402658897477103635695094663863263715656147393714992826314997131300356493930402031909297614876849531655668351632931434097545600446201646868694859957208179260820329589826694368821388567308649269144689956980666145441516875987903209034026319843703000067972284753403296739917049570185374253102182385566543350219544619908345202433282295895672385107711973406926937117154997604945393055941541881133766226339402776491562446714572365352968395704711734123709949452495863896489307228766476472748125405005691677147294862725953499556056259733939913310952773363929253174775039451824643591653252296727873898171380301359127437052528692510233895675128563363287053042893517522787463594442341434400029293442009375111690759721705138265717209490622975866887007967723706057568915964252586297923857480868703625511547947433810874017610059969036550145⟩

def RB : Int × Int × Int := (0, -17, 16)

def RGB : GForm := ⟨0, 0, -8, -19, -3, 4⟩

theorem tabB : ∀ κ ∈ cl_KL, ∀ x : clCV, ∀ f : Bool,
    (∀ c ∈ pattern 577 qrm jj f κ (cl_red (2 * κ)) (cl_kg x) (cl_kg (cl_redG (3, true, false, false) x)), c < 4) ∧
      bit CB.EM (idx (pattern 577 qrm jj f κ (cl_red (2 * κ)) (cl_kg x) (cl_kg (cl_redG (3, true, false, false) x))) 0) =
        true := by
  decide +kernel

theorem blkB_0 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 0 + k)) = true := by
  decide +kernel

theorem blkB_1 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 1 + k)) = true := by
  decide +kernel

theorem blkB_2 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 2 + k)) = true := by
  decide +kernel

theorem blkB_3 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 3 + k)) = true := by
  decide +kernel

theorem blkB_4 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 4 + k)) = true := by
  decide +kernel

theorem blkB_5 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 5 + k)) = true := by
  decide +kernel

theorem blkB_6 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 6 + k)) = true := by
  decide +kernel

theorem blkB_7 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 7 + k)) = true := by
  decide +kernel

theorem blkB_8 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 8 + k)) = true := by
  decide +kernel

theorem blkB_9 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 9 + k)) = true := by
  decide +kernel

theorem blkB_10 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 10 + k)) = true := by
  decide +kernel

theorem blkB_11 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 11 + k)) = true := by
  decide +kernel

theorem blkB_12 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 12 + k)) = true := by
  decide +kernel

theorem blkB_13 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 13 + k)) = true := by
  decide +kernel

theorem blkB_14 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 14 + k)) = true := by
  decide +kernel

theorem blkB_15 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 15 + k)) = true := by
  decide +kernel

theorem blkB_16 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 16 + k)) = true := by
  decide +kernel

theorem blkB_17 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 17 + k)) = true := by
  decide +kernel

theorem blkB_18 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 18 + k)) = true := by
  decide +kernel

theorem blkB_19 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 19 + k)) = true := by
  decide +kernel

theorem blkB_20 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 20 + k)) = true := by
  decide +kernel

theorem blkB_21 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 21 + k)) = true := by
  decide +kernel

theorem blkB_22 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 22 + k)) = true := by
  decide +kernel

theorem blkB_23 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 23 + k)) = true := by
  decide +kernel

theorem blkB_24 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 24 + k)) = true := by
  decide +kernel

theorem blkB_25 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 25 + k)) = true := by
  decide +kernel

theorem blkB_26 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 26 + k)) = true := by
  decide +kernel

theorem blkB_27 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 27 + k)) = true := by
  decide +kernel

theorem blkB_28 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 28 + k)) = true := by
  decide +kernel

theorem blkB_29 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 29 + k)) = true := by
  decide +kernel

theorem blkB_30 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 30 + k)) = true := by
  decide +kernel

theorem blkB_31 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 31 + k)) = true := by
  decide +kernel

theorem blkB_32 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 32 + k)) = true := by
  decide +kernel

theorem blkB_33 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 33 + k)) = true := by
  decide +kernel

theorem blkB_34 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 34 + k)) = true := by
  decide +kernel

theorem blkB_35 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 35 + k)) = true := by
  decide +kernel

theorem blkB_36 : allBelow 16 (fun k => chkBase 577 qrm jj sqT invT W CB (16 * 36 + k)) = true := by
  decide +kernel

theorem chkB : ∀ i < 577 + 1, chkBase 577 qrm jj sqT invT W CB i = true :=
  all_of_blocks (B := 16) (n := 37) (by norm_num) (by
    intro m hm
    interval_cases m
    exacts [blkB_0, blkB_1, blkB_2, blkB_3, blkB_4, blkB_5, blkB_6, blkB_7, blkB_8, blkB_9, blkB_10, blkB_11, blkB_12, blkB_13, blkB_14, blkB_15, blkB_16, blkB_17, blkB_18, blkB_19, blkB_20, blkB_21, blkB_22, blkB_23, blkB_24, blkB_25, blkB_26, blkB_27, blkB_28, blkB_29, blkB_30, blkB_31, blkB_32, blkB_33, blkB_34, blkB_35, blkB_36])

theorem caseB {a b M e : ℤ} (hab : IsCoprime a b) (hMe : IsCoprime M e) (h1 : -577 * M * M = q1 1 1 a b)
    (h2 : -1 * e * e = q2 1 1 a b) : False := by
  have hidA : (577 : ℤ) * (-577 * M * M - q1 1 1 a b) =
      lin CB.TA M a b * lin CB.SA M a b - 2 * (lin RB M a b * lin RB M a b) := by
    simp only [CB, RB, lin, q1]; ring
  have hTSA : lin CB.TA M a b * lin CB.SA M a b = 2 * (lin RB M a b * lin RB M a b) := by
    rw [sub_eq_zero.mpr h1, mul_zero] at hidA; linear_combination -hidA
  have hidG : (577 : GaussianInt) * ⟨-577 * M * M - q1 1 1 a b, -1 * e * e - q2 1 1 a b⟩ =
      gv CB.TG M e a b * gv CB.SG M e a b - ⟨1, -1⟩ * (gv RGB M e a b * gv RGB M e a b) := by
    apply Zsqrtd.ext <;> simp [CB, RGB, gv, GForm.re, GForm.im, q1, q2] <;> ring
  have hTSG : gv CB.TG M e a b * gv CB.SG M e a b =
      cl_kg (3, true, false, false) * (gv RGB M e a b * gv RGB M e a b) := by
    have hQ : (⟨-577 * M * M - q1 1 1 a b, -1 * e * e - q2 1 1 a b⟩ : GaussianInt) = 0 := by
      rw [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2]; rfl
    rw [hQ, mul_zero] at hidG
    rw [show cl_kg (3, true, false, false) = ⟨1, -1⟩ by decide +kernel]
    linear_combination -hidG
  by_cases hT0 : lin CB.TA M a b = 0
  · -- `T = 0` forces `R = 0`: the point is `±(16, 17)`, where an equation fails
    have hR : lin RB M a b = 0 := by
      rw [hT0, zero_mul] at hTSA
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hTSA.symm).resolve_left (by norm_num))
    simp only [CB, RB, lin] at hT0 hR
    have hl : (17 : ℤ) * a = 16 * b := mul_left_cancel₀ (show (577 : ℤ) ≠ 0 by norm_num)
      (by linear_combination 0 * hT0 - 577 * hR)
    obtain ⟨haa, hbb, hab'⟩ := line_pt hab (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) hl
    have e1 : (-577 : ℤ) * (M * M) = -577 := by
      unfold q1 at h1; linear_combination h1 + haa - hbb - 2 * hab'
    have e2 : (-1 : ℤ) * (e * e) = 511 := by
      unfold q2 at h2; linear_combination h2 + haa - hbb + 2 * hab'
    nlinarith [mul_self_nonneg e, e2]
  obtain ⟨κ, u, v, hκ, hu, hv⟩ := classZ (c := 2) (by decide +kernel) hT0 hTSA
    (cd_genZ (k := 2) (D := 665858) hab ⟨2, by norm_num⟩
      ⟨9232, 9232, -38082, by simp only [CB, RB, lin]; ring⟩ ⟨9809, 9809, 1154, by simp only [CB, RB, lin]; ring⟩)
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
    (cd_genGk (k := 2) (D := ⟨665858, 0⟩) hMe ⟨⟨2, 0⟩, by decide +kernel⟩
      ⟨⟨0, -577⟩, ⟨0, -577⟩, ⟨0, 0⟩, by apply Zsqrtd.ext <;> simp [CB, RGB, gv, GForm.re, GForm.im] <;> ring⟩
      ⟨⟨2308, 1731⟩, ⟨-2308, -1731⟩, ⟨-12694, 31158⟩, by apply Zsqrtd.ext <;> simp [CB, RGB, gv, GForm.re, GForm.im] <;> ring⟩)
  exact no_point2 (p := 577) (qrm := qrm) (j := jj) (C := CB) (by norm_num) (by norm_num) qrMul qrSq sqT_ok invT_ok hj chkB
    (by decide +kernel) hab hMe h1 h2 hu hv hγ hδ (tabB κ hκ x)


/-! ## Assembly -/

/-- **The class `d = 2`.** `N² = 2·M⁴ + 2·577²·e⁴` has no solution with `M, e` coprime. -/
theorem no_quart_d2 {M e N : ℤ} (hMe : IsCoprime M e)
    (hN : N * N = 2 * (M * M * (M * M)) + 2 * (577 * 577) * (e * e * (e * e))) : False := by
  obtain ⟨a, b, hab, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := reduce2 hMe hN
  · exact caseA hab hMe h1 h2
  · have hpz : Prime (577 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    have hM : (577 : ℤ) ∣ M := by
      have : (577 : ℤ) ∣ M * M := ⟨-q1 1 1 a b, by linear_combination -h1⟩
      exact (hpz.dvd_mul.mp this).elim id id
    obtain ⟨M', rfl⟩ := hM
    have h1' : -577 * M' * M' = q1 1 1 a b :=
      mul_left_cancel₀ (show (577 : ℤ) ≠ 0 by norm_num) (by linear_combination h1)
    have h2' : -1 * e * e = q2 1 1 a b :=
      mul_left_cancel₀ (show (577 : ℤ) ≠ 0 by norm_num) (by linear_combination h2)
    exact caseB hab hMe.of_mul_left_right h1' h2'

end CongruentNumberCurves.RankV2.HardPrimes.P577.D2

/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.SecondDescent
public import CongruentNumberCurves.RankV2.HardPrimes.CheckD2
public import CongruentNumberCurves.RankV2.HardPrimes.P569.ClassLemmaQ

/-!
# The class `d = 2` of `E′ : Y² = X³ + 4·569²·X` (written by `gen_d2.py`)

`N² = 2·M⁴ + 2·569²·e⁴` has no solution with `M, e` coprime. `reduce` with `(r, s) = (1, 1)` and `m = 569` leaves the
cases A `(t₁, t₂) = (-1, -569)` and B `(-569, -1)`. In each case a rational tangent of `t₁·M² = q1` and a Gaussian
tangent of `t₁·M² + i·t₂·e² = (1 + i)(a + bi)²` give square classes (`classZ`, `classG`); their degenerate points are
excluded by hand, and `CheckD2.no_point2` refutes the rest modulo `569²` with the kernel check `chkBase`.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2.HardPrimes.P569.D2

open CongruentNumberCurves.RankV2.SecondDescent CongruentNumberCurves.RankV2.HardPrimes CongruentNumberCurves.RankV2.HardPrimes.P569.Q

/-- The squares modulo `569`. -/
def qrm : Nat := 1659063829035999313243075450200221731197145067949577560751807459144521302817644370226852306627126978169469589308105459831356226785850637659801640145872849310330517749983158

theorem qrMul : qrMulOk 569 qrm = true := by decide +kernel

theorem qrSq : qrSqOk 569 qrm = true := by decide +kernel

/-- `jj² ≡ -1 (mod 569²)`, `13 + 20·jj ≡ 0 (mod 569)`. -/
def jj : Int := 5604

theorem hj : (((569 * 569 : Nat)) : Int) ∣ jj * jj + 1 := ⟨97, by norm_num [jj]⟩

theorem kg_ne : ∀ x : clCV, cl_kg x ≠ 0 := by decide +kernel

/-- The Gaussian value of a form. -/
def gv (F : GForm) (M e a b : Int) : GaussianInt := ⟨F.re M e a b, F.im M e a b⟩

/-- Field width of the tables. -/
def W : Nat := 10

/-- A square root modulo `569` of every nonzero square, in fields of `W` bits. -/
def sqT : Nat := 61085444727675638004688992281121048068507191461388656075306964444988239689783036654933416922637674774286587356831977595394388927090447481517002588156030380143103265557101259000362103826798004887689127236298437813380876463700999647802216344593130347213696496788156797057140981219075906807800002046928049613734632705749327516053466590426442449029785739969233853654056645743499616395771354260416937968785213428248398325513816781899734256848433542456483216997293902157791684540127410357071400592673543498926568930374449287898491467552933693910948672484656900861081429378830238933494030111541698739257315757992602140827455753102155784500773268044644208504040271068218395679795786415801520179636720304887649908907343904558548908468183214335228870497668074075590477380522201398011643967029459039878867679139735800342847535456008567197341654739064476671393211772258760213072753249742999149844384408331685610055046562085380080077675370121371981231827046432625779994789555375488320582035039212307509293433832149693763973141228943869643824471058809777983500892740363037684079391974012874286196959818857477345319343513412478328091132753453711987870802046520964074578830313038155375216698818512132679892960239695007717268009105379275085419014824289149384605626117615914259230203351477866042029896087749841346510821506457801561626199449164217297804820452110899320526533594037638488504595969103768706449156719854370521785080856890603459153140471695629812386652077263262916928394195591553231701912231795980278873554187417263655268782351754385993678842096812185002406289504747197718582778645702689207909326374810630312122248614338592809323767255660061368632869825571144671961110111164920223553320176026922046113227392764603270144

theorem sqT_ok : sqTabOk 569 qrm sqT W = true := by decide +kernel

/-- The inverse modulo `569` of every nonzero residue, in fields of `W` bits. -/
def invT : Nat := 402657682432176791422078266499563844589332857610459114708418453509224129766065477928251691843414507210876158806919403128524253768646717886302394651588536896993734234409571997375237227566716191309480157276707621647525056126587592431860081944630370224498327312166393665856282554776600863810481435981335251204879463083225391183862626915034931060667769392167717647309446235656098832512311754772899297146381504778177253592968758661993877009143035232377930946566285523856509858831367338218415584653036409288078221366487044798735317856549511495019052167967776100265967939803498200996063864186652019971584130351358415387570953055120493827809017602264883256254509847662688643006768409434194159588645777813174012394279393193848656792368242943279744566052964905023271311692914521990594183186234015062960562751404565608673122432780220414646354253491794475854643366552787241614365851241572637683072626305071102809472918382744540302302046131895572851939037553585378495128511201962973457177260945118912814456199693484261520034175238571405824122454930027324163499905827089272834832459163431858173520563064455559207302897101421570092885487335139378873093041394771081213018083867492723593127298537679612891793680950486438921463173084366031026047371508695029685661490396754084130773503756066996197699475356723217136893194133475371978888627059769517040521019130439579521214123693007322499835302501345645539644569045310790238316364868726551763157631427326403313387038933576439681547158442054758802417849461679305773348998501833735966010192924405527095699042267415116436502014159825773620410927330827475552300465089847397418592285011703399008735655893509700001589137578762446546885677345549354319579666161773045871312864721154715157504

theorem invT_ok : invOk 569 invT W = true := by decide +kernel


/-! ## From the 12 cases of `reduce` to two -/

theorem q1_rot (r s a b : Int) : q1 r s b (-a) = -q1 r s a b := by unfold q1; ring

theorem q2_rot (r s a b : Int) : q2 r s b (-a) = -q2 r s a b := by unfold q2; ring

/-- n = 569, d = 2, G = 1, t = 2: no points modulo 2^3. -/
theorem e_case_569_2_G1_t2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 2 * (M * M) = 1 * q1 1 1 a b) (h2 : 1138 * (e * e) = 1 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 3) (AU := 4) (AZ := 1) (BA := 5) (BU := 4)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 569, d = 2, G = 1, t = (-2): no points modulo 2^3. -/
theorem e_case_569_2_G1_tm2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-2) * (M * M) = 1 * q1 1 1 a b) (h2 : (-1138) * (e * e) = 1 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 3) (AU := 64) (AZ := 1) (BA := 65) (BU := 64)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 569, d = 2, G = 1, t = 4: no points modulo 2^2. -/
theorem e_case_569_2_G1_t4 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 4 * (M * M) = 1 * q1 1 1 a b) (h2 : 2276 * (e * e) = 1 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 1) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 569, d = 2, G = 1, t = (-4): no points modulo 2^2. -/
theorem e_case_569_2_G1_tm4 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-4) * (M * M) = 1 * q1 1 1 a b) (h2 : (-2276) * (e * e) = 1 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 1) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 569, d = 2, G = 569, t = 2: no points modulo 2^3. -/
theorem e_case_569_2_G569_t2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 2 * (M * M) = 569 * q1 1 1 a b) (h2 : 1138 * (e * e) = 569 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 3) (AU := 4) (AZ := 1) (BA := 5) (BU := 4)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 569, d = 2, G = 569, t = (-2): no points modulo 2^3. -/
theorem e_case_569_2_G569_tm2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-2) * (M * M) = 569 * q1 1 1 a b) (h2 : (-1138) * (e * e) = 569 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 3) (AU := 64) (AZ := 1) (BA := 65) (BU := 64)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 569, d = 2, G = 569, t = 4: no points modulo 2^2. -/
theorem e_case_569_2_G569_t4 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 4 * (M * M) = 569 * q1 1 1 a b) (h2 : 2276 * (e * e) = 569 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 1) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 569, d = 2, G = 569, t = (-4): no points modulo 2^2. -/
theorem e_case_569_2_G569_tm4 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-4) * (M * M) = 569 * q1 1 1 a b) (h2 : (-2276) * (e * e) = 569 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 1) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

theorem reduce2 {M e N : ℤ} (hMe : IsCoprime M e)
    (hN : N * N = 2 * (M * M * (M * M)) + 2 * (569 * 569) * (e * e * (e * e))) :
    ∃ a b : ℤ, IsCoprime a b ∧
      ((-1 * M * M = q1 1 1 a b ∧ -569 * e * e = q2 1 1 a b) ∨
       (-1 * M * M = 569 * q1 1 1 a b ∧ -569 * e * e = 569 * q2 1 1 a b)) := by
  obtain ⟨a, b, G, t, hab, hG, hGm, -, htd, h1, h2⟩ :=
    reduce (r := 1) (s := 1) (m := 569) (N := N) (by norm_num) (by norm_num) hMe
      (by linear_combination hN)
  obtain ⟨hGd, hGe⟩ := pos_divisor_cases (m := 569) hG (by exact_mod_cast hGm) (by norm_num)
  obtain ⟨htd', hte⟩ := divisor_cases (k := 4)
    (by have := htd; norm_num at this ⊢; exact this) (by norm_num)
  rw [show Nat.divisors 569 = {1, 569} from by decide +kernel] at hGd
  rw [show Nat.divisors 4 = {1, 2, 4} from by decide +kernel] at htd'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hGd htd'
  rcases hGd with hx | hx <;> rw [hx] at hGe <;> push_cast at hGe <;> subst hGe <;>
    rcases htd' with hy | hy | hy <;> rw [hy] at hte <;> push_cast at hte <;>
    rcases hte with rfl | rfl
  · exact ⟨b, -a, hab.symm.neg_right, Or.inl ⟨by rw [q1_rot]; linear_combination -h1,
      by rw [q2_rot]; linear_combination -h2⟩⟩
  · exact ⟨a, b, hab, Or.inl ⟨by linear_combination h1, by linear_combination h2⟩⟩
  · exact (e_case_569_2_G1_t2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_569_2_G1_tm2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_569_2_G1_t4 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_569_2_G1_tm4 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact ⟨b, -a, hab.symm.neg_right, Or.inr ⟨by rw [q1_rot]; linear_combination -h1,
      by rw [q2_rot]; linear_combination -h2⟩⟩
  · exact ⟨a, b, hab, Or.inr ⟨by linear_combination h1, by linear_combination h2⟩⟩
  · exact (e_case_569_2_G569_t2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_569_2_G569_tm2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_569_2_G569_t4 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_569_2_G569_tm4 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim


/-! ## Case A: `-1·M² = q1(1, 1, a, b)`, `-569·e² = q2(1, 1, a, b)` -/

/-- The data of case A: rational tangent `T·S − 2·R² = 1·Q` (det 2), Gaussian tangent
`T·S − (569 + -569i)·R² = 169·Q` (det 4394 + 0i), and the 16 allowed patterns. -/
def CA : D2C := ⟨-1, -569, true, (1, 1, 1), (-1, 1, 1), ⟨3, 2, 1138, 1707, 57, -85⟩, ⟨-39, 26, 26174, -5121, -735, -1109⟩,
  509955508977448949525991005454473144361399882558729051741387370097117547673412418367576746243425115201629447556130198062661994965861220600776631239828895297838474009663678458906953219757488954677948784780670243280393522231407498661201151007276475256885092043967192372043394841043171464639216258154096729182839904023106282263388118260649710291029886493102689999518087971598212646287585274023567498130107709874318409371576074285902486870038883364656124173358100508102403441552723038548510362751893730157047629483462469895240626322750337400786763079506723210505010327690195751477592497637989910960653623252123608259525579439400722013585238799211437503393736953328658505716099279620281450156329532140933911275591974384603798192393791243491280667379558274858952253190367177501424358941671754305277654386917973279640433494746273438833713634969968952625973902312840185846119761730980779633774190167599174832434358831554196171791919178034575649727696107467025142311903407529555212434059603558168305244765704925295274249271618877237677077265589520128720010354508252985074852757448281974075022132357140853377788766699735922327213699572515151724920117607928094083776286328731183235663070538625080244287219903116034671373661765783772333081600⟩

def RA : Int × Int × Int := (0, -1, 0)

def RGA : GForm := ⟨0, 0, -184, -185, -5, 12⟩

theorem tabA : ∀ κ ∈ cl_KL, ∀ x : clCV, ∀ f : Bool,
    (∀ c ∈ pattern 569 qrm jj f κ (cl_red (2 * κ)) (cl_kg x) (cl_kg (cl_redG (3, true, true, true, false, false) x)), c < 4) ∧
      bit CA.EM (idx (pattern 569 qrm jj f κ (cl_red (2 * κ)) (cl_kg x) (cl_kg (cl_redG (3, true, true, true, false, false) x))) 0) =
        true := by
  decide +kernel

theorem blkA_0 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 0 + k)) = true := by
  decide +kernel

theorem blkA_1 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 1 + k)) = true := by
  decide +kernel

theorem blkA_2 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 2 + k)) = true := by
  decide +kernel

theorem blkA_3 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 3 + k)) = true := by
  decide +kernel

theorem blkA_4 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 4 + k)) = true := by
  decide +kernel

theorem blkA_5 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 5 + k)) = true := by
  decide +kernel

theorem blkA_6 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 6 + k)) = true := by
  decide +kernel

theorem blkA_7 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 7 + k)) = true := by
  decide +kernel

theorem blkA_8 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 8 + k)) = true := by
  decide +kernel

theorem blkA_9 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 9 + k)) = true := by
  decide +kernel

theorem blkA_10 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 10 + k)) = true := by
  decide +kernel

theorem blkA_11 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 11 + k)) = true := by
  decide +kernel

theorem blkA_12 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 12 + k)) = true := by
  decide +kernel

theorem blkA_13 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 13 + k)) = true := by
  decide +kernel

theorem blkA_14 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 14 + k)) = true := by
  decide +kernel

theorem blkA_15 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 15 + k)) = true := by
  decide +kernel

theorem blkA_16 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 16 + k)) = true := by
  decide +kernel

theorem blkA_17 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 17 + k)) = true := by
  decide +kernel

theorem blkA_18 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 18 + k)) = true := by
  decide +kernel

theorem blkA_19 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 19 + k)) = true := by
  decide +kernel

theorem blkA_20 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 20 + k)) = true := by
  decide +kernel

theorem blkA_21 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 21 + k)) = true := by
  decide +kernel

theorem blkA_22 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 22 + k)) = true := by
  decide +kernel

theorem blkA_23 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 23 + k)) = true := by
  decide +kernel

theorem blkA_24 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 24 + k)) = true := by
  decide +kernel

theorem blkA_25 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 25 + k)) = true := by
  decide +kernel

theorem blkA_26 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 26 + k)) = true := by
  decide +kernel

theorem blkA_27 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 27 + k)) = true := by
  decide +kernel

theorem blkA_28 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 28 + k)) = true := by
  decide +kernel

theorem blkA_29 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 29 + k)) = true := by
  decide +kernel

theorem blkA_30 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 30 + k)) = true := by
  decide +kernel

theorem blkA_31 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 31 + k)) = true := by
  decide +kernel

theorem blkA_32 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 32 + k)) = true := by
  decide +kernel

theorem blkA_33 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 33 + k)) = true := by
  decide +kernel

theorem blkA_34 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 34 + k)) = true := by
  decide +kernel

theorem blkA_35 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CA (16 * 35 + k)) = true := by
  decide +kernel

theorem chkA : ∀ i < 569 + 1, chkBase 569 qrm jj sqT invT W CA i = true :=
  all_of_blocks (B := 16) (n := 36) (by norm_num) (by
    intro m hm
    interval_cases m
    exacts [blkA_0, blkA_1, blkA_2, blkA_3, blkA_4, blkA_5, blkA_6, blkA_7, blkA_8, blkA_9, blkA_10, blkA_11, blkA_12, blkA_13, blkA_14, blkA_15, blkA_16, blkA_17, blkA_18, blkA_19, blkA_20, blkA_21, blkA_22, blkA_23, blkA_24, blkA_25, blkA_26, blkA_27, blkA_28, blkA_29, blkA_30, blkA_31, blkA_32, blkA_33, blkA_34, blkA_35])

theorem caseA {a b M e : ℤ} (hab : IsCoprime a b) (hMe : IsCoprime M e) (h1 : -1 * M * M = q1 1 1 a b)
    (h2 : -569 * e * e = q2 1 1 a b) : False := by
  have hidA : (1 : ℤ) * (-1 * M * M - q1 1 1 a b) =
      lin CA.TA M a b * lin CA.SA M a b - 2 * (lin RA M a b * lin RA M a b) := by
    simp only [CA, RA, lin, q1]; ring
  have hTSA : lin CA.TA M a b * lin CA.SA M a b = 2 * (lin RA M a b * lin RA M a b) := by
    rw [sub_eq_zero.mpr h1, mul_zero] at hidA; linear_combination -hidA
  have hidG : (169 : GaussianInt) * ⟨-1 * M * M - q1 1 1 a b, -569 * e * e - q2 1 1 a b⟩ =
      gv CA.TG M e a b * gv CA.SG M e a b - ⟨569, -569⟩ * (gv RGA M e a b * gv RGA M e a b) := by
    apply Zsqrtd.ext <;> simp [CA, RGA, gv, GForm.re, GForm.im, q1, q2] <;> ring
  have hTSG : gv CA.TG M e a b * gv CA.SG M e a b =
      cl_kg (3, true, true, true, false, false) * (gv RGA M e a b * gv RGA M e a b) := by
    have hQ : (⟨-1 * M * M - q1 1 1 a b, -569 * e * e - q2 1 1 a b⟩ : GaussianInt) = 0 := by
      rw [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2]; rfl
    rw [hQ, mul_zero] at hidG
    rw [show cl_kg (3, true, true, true, false, false) = ⟨569, -569⟩ by decide +kernel]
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
    have e2 : (-569 : ℤ) * (e * e) = -1 := by
      unfold q2 at h2; linear_combination h2 + haa - hbb + 2 * hab'
    have := e2
    generalize e * e = X at this
    omega
  obtain ⟨κ, u, v, hκ, hu, hv⟩ := classZ (c := 2) (by decide +kernel) hT0 hTSA
    (cd_genZ (k := 1) (D := 2) hab ⟨7397, by norm_num⟩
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
    (cd_genGk (k := 3) (D := ⟨4394, 0⟩) hMe ⟨⟨736880036, 0⟩, by decide +kernel⟩
      ⟨⟨507, -338⟩, ⟨-39, -26⟩, ⟨0, 0⟩, by apply Zsqrtd.ext <;> simp [CA, RGA, gv, GForm.re, GForm.im] <;> ring⟩
      ⟨⟨117, 598⟩, ⟨-39, 26⟩, ⟨-26, 9594⟩, by apply Zsqrtd.ext <;> simp [CA, RGA, gv, GForm.re, GForm.im] <;> ring⟩)
  exact no_point2 (p := 569) (qrm := qrm) (j := jj) (C := CA) (by norm_num) (by norm_num) qrMul qrSq sqT_ok invT_ok hj chkA
    (by decide +kernel) hab hMe h1 h2 hu hv hγ hδ (tabA κ hκ x)


/-! ## Case B: `-569·M² = q1(1, 1, a, b)`, `-1·e² = q2(1, 1, a, b)` -/

/-- The data of case B: rational tangent `T·S − 2·R² = 569·Q` (det 647522), Gaussian tangent
`T·S − (1 + -1i)·R² = 96161·Q` (det 1422605834 + 0i), and the 16 allowed patterns. -/
def CB : D2C := ⟨-569, -1, false, (569, 3, 31), (-569, 3, 31), ⟨1138, -1707, 3, -2, 57, 85⟩, ⟨-14794, -22191, 9, 46, -1305, 259⟩,
  522194440736971970281422507497503960548940364096791739207333879905747688189971122402822426253583575083481541799560301263511593320340489714832715535922699458489747500207959898525883181730987096579507803871324755627226397103473229638726391763089548120309091245243595486400018031121623347146876394885905411675171441535431483926302829156684458035178451468256626873651437895286399738977701485212379311994864916598402658897477103635695094663863263715656147393714992826314997131300356493930402031909297614876849531655668351632931434097545600446201646868694859957208179260820329589826694368821388567308649269144689956980666145441516875987903209034026319843703000067972284753403296739917049570185374253102182385566543350219544619908345202433282295895672385107711973406926937117154997604945393055941541881133766226339402776491562446714572365352968395704711734123709949452495863896489307228766476472748125405005691677147294862725953499556056259733939913310952773363929253174775039451824643591653252296727873898171380301359127437052528692510233895675128563363287053042893517522787463594442341434400029293442009375111690759721705138265717209490622975866887007967723706057568915964252586297923857480868703625511547947433810874017610059969036550145⟩

def RB : Int × Int × Int := (0, -17, 14)

def RGB : GForm := ⟨0, 0, 100, 241, -5, 12⟩

theorem tabB : ∀ κ ∈ cl_KL, ∀ x : clCV, ∀ f : Bool,
    (∀ c ∈ pattern 569 qrm jj f κ (cl_red (2 * κ)) (cl_kg x) (cl_kg (cl_redG (3, true, false, false, false, false) x)), c < 4) ∧
      bit CB.EM (idx (pattern 569 qrm jj f κ (cl_red (2 * κ)) (cl_kg x) (cl_kg (cl_redG (3, true, false, false, false, false) x))) 0) =
        true := by
  decide +kernel

theorem blkB_0 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 0 + k)) = true := by
  decide +kernel

theorem blkB_1 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 1 + k)) = true := by
  decide +kernel

theorem blkB_2 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 2 + k)) = true := by
  decide +kernel

theorem blkB_3 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 3 + k)) = true := by
  decide +kernel

theorem blkB_4 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 4 + k)) = true := by
  decide +kernel

theorem blkB_5 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 5 + k)) = true := by
  decide +kernel

theorem blkB_6 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 6 + k)) = true := by
  decide +kernel

theorem blkB_7 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 7 + k)) = true := by
  decide +kernel

theorem blkB_8 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 8 + k)) = true := by
  decide +kernel

theorem blkB_9 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 9 + k)) = true := by
  decide +kernel

theorem blkB_10 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 10 + k)) = true := by
  decide +kernel

theorem blkB_11 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 11 + k)) = true := by
  decide +kernel

theorem blkB_12 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 12 + k)) = true := by
  decide +kernel

theorem blkB_13 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 13 + k)) = true := by
  decide +kernel

theorem blkB_14 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 14 + k)) = true := by
  decide +kernel

theorem blkB_15 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 15 + k)) = true := by
  decide +kernel

theorem blkB_16 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 16 + k)) = true := by
  decide +kernel

theorem blkB_17 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 17 + k)) = true := by
  decide +kernel

theorem blkB_18 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 18 + k)) = true := by
  decide +kernel

theorem blkB_19 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 19 + k)) = true := by
  decide +kernel

theorem blkB_20 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 20 + k)) = true := by
  decide +kernel

theorem blkB_21 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 21 + k)) = true := by
  decide +kernel

theorem blkB_22 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 22 + k)) = true := by
  decide +kernel

theorem blkB_23 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 23 + k)) = true := by
  decide +kernel

theorem blkB_24 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 24 + k)) = true := by
  decide +kernel

theorem blkB_25 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 25 + k)) = true := by
  decide +kernel

theorem blkB_26 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 26 + k)) = true := by
  decide +kernel

theorem blkB_27 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 27 + k)) = true := by
  decide +kernel

theorem blkB_28 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 28 + k)) = true := by
  decide +kernel

theorem blkB_29 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 29 + k)) = true := by
  decide +kernel

theorem blkB_30 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 30 + k)) = true := by
  decide +kernel

theorem blkB_31 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 31 + k)) = true := by
  decide +kernel

theorem blkB_32 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 32 + k)) = true := by
  decide +kernel

theorem blkB_33 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 33 + k)) = true := by
  decide +kernel

theorem blkB_34 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 34 + k)) = true := by
  decide +kernel

theorem blkB_35 : allBelow 16 (fun k => chkBase 569 qrm jj sqT invT W CB (16 * 35 + k)) = true := by
  decide +kernel

theorem chkB : ∀ i < 569 + 1, chkBase 569 qrm jj sqT invT W CB i = true :=
  all_of_blocks (B := 16) (n := 36) (by norm_num) (by
    intro m hm
    interval_cases m
    exacts [blkB_0, blkB_1, blkB_2, blkB_3, blkB_4, blkB_5, blkB_6, blkB_7, blkB_8, blkB_9, blkB_10, blkB_11, blkB_12, blkB_13, blkB_14, blkB_15, blkB_16, blkB_17, blkB_18, blkB_19, blkB_20, blkB_21, blkB_22, blkB_23, blkB_24, blkB_25, blkB_26, blkB_27, blkB_28, blkB_29, blkB_30, blkB_31, blkB_32, blkB_33, blkB_34, blkB_35])

theorem caseB {a b M e : ℤ} (hab : IsCoprime a b) (hMe : IsCoprime M e) (h1 : -569 * M * M = q1 1 1 a b)
    (h2 : -1 * e * e = q2 1 1 a b) : False := by
  have hidA : (569 : ℤ) * (-569 * M * M - q1 1 1 a b) =
      lin CB.TA M a b * lin CB.SA M a b - 2 * (lin RB M a b * lin RB M a b) := by
    simp only [CB, RB, lin, q1]; ring
  have hTSA : lin CB.TA M a b * lin CB.SA M a b = 2 * (lin RB M a b * lin RB M a b) := by
    rw [sub_eq_zero.mpr h1, mul_zero] at hidA; linear_combination -hidA
  have hidG : (96161 : GaussianInt) * ⟨-569 * M * M - q1 1 1 a b, -1 * e * e - q2 1 1 a b⟩ =
      gv CB.TG M e a b * gv CB.SG M e a b - ⟨1, -1⟩ * (gv RGB M e a b * gv RGB M e a b) := by
    apply Zsqrtd.ext <;> simp [CB, RGB, gv, GForm.re, GForm.im, q1, q2] <;> ring
  have hTSG : gv CB.TG M e a b * gv CB.SG M e a b =
      cl_kg (3, true, false, false, false, false) * (gv RGB M e a b * gv RGB M e a b) := by
    have hQ : (⟨-569 * M * M - q1 1 1 a b, -1 * e * e - q2 1 1 a b⟩ : GaussianInt) = 0 := by
      rw [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2]; rfl
    rw [hQ, mul_zero] at hidG
    rw [show cl_kg (3, true, false, false, false, false) = ⟨1, -1⟩ by decide +kernel]
    linear_combination -hidG
  by_cases hT0 : lin CB.TA M a b = 0
  · -- `T = 0` forces `R = 0`: the point is `±(14, 17)`, where an equation fails
    have hR : lin RB M a b = 0 := by
      rw [hT0, zero_mul] at hTSA
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hTSA.symm).resolve_left (by norm_num))
    simp only [CB, RB, lin] at hT0 hR
    have hl : (17 : ℤ) * a = 14 * b := mul_left_cancel₀ (show (569 : ℤ) ≠ 0 by norm_num)
      (by linear_combination 0 * hT0 - 569 * hR)
    obtain ⟨haa, hbb, hab'⟩ := line_pt hab (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) hl
    have e1 : (-569 : ℤ) * (M * M) = -569 := by
      unfold q1 at h1; linear_combination h1 + haa - hbb - 2 * hab'
    have e2 : (-1 : ℤ) * (e * e) = 383 := by
      unfold q2 at h2; linear_combination h2 + haa - hbb + 2 * hab'
    nlinarith [mul_self_nonneg e, e2]
  obtain ⟨κ, u, v, hκ, hu, hv⟩ := classZ (c := 2) (by decide +kernel) hT0 hTSA
    (cd_genZ (k := 2) (D := 647522) hab ⟨338, by norm_num⟩
      ⟨7966, 7966, -35278, by simp only [CB, RB, lin]; ring⟩ ⟨9673, 9673, 3414, by simp only [CB, RB, lin]; ring⟩)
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
    (cd_genGk (k := 3) (D := ⟨1422605834, 0⟩) hMe ⟨⟨2276, 0⟩, by decide +kernel⟩
      ⟨⟨192322, 288483⟩, ⟨-14794, 22191⟩, ⟨0, 0⟩, by apply Zsqrtd.ext <;> simp [CB, RGB, gv, GForm.re, GForm.im] <;> ring⟩
      ⟨⟨-340262, 66573⟩, ⟨14794, 22191⟩, ⟨2085954, -5044754⟩, by apply Zsqrtd.ext <;> simp [CB, RGB, gv, GForm.re, GForm.im] <;> ring⟩)
  exact no_point2 (p := 569) (qrm := qrm) (j := jj) (C := CB) (by norm_num) (by norm_num) qrMul qrSq sqT_ok invT_ok hj chkB
    (by decide +kernel) hab hMe h1 h2 hu hv hγ hδ (tabB κ hκ x)


/-! ## Assembly -/

/-- **The class `d = 2`.** `N² = 2·M⁴ + 2·569²·e⁴` has no solution with `M, e` coprime. -/
theorem no_quart_d2 {M e N : ℤ} (hMe : IsCoprime M e)
    (hN : N * N = 2 * (M * M * (M * M)) + 2 * (569 * 569) * (e * e * (e * e))) : False := by
  obtain ⟨a, b, hab, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := reduce2 hMe hN
  · exact caseA hab hMe h1 h2
  · have hpz : Prime (569 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    have hM : (569 : ℤ) ∣ M := by
      have : (569 : ℤ) ∣ M * M := ⟨-q1 1 1 a b, by linear_combination -h1⟩
      exact (hpz.dvd_mul.mp this).elim id id
    obtain ⟨M', rfl⟩ := hM
    have h1' : -569 * M' * M' = q1 1 1 a b :=
      mul_left_cancel₀ (show (569 : ℤ) ≠ 0 by norm_num) (by linear_combination h1)
    have h2' : -1 * e * e = q2 1 1 a b :=
      mul_left_cancel₀ (show (569 : ℤ) ≠ 0 by norm_num) (by linear_combination h2)
    exact caseB hab hMe.of_mul_left_right h1' h2'

end CongruentNumberCurves.RankV2.HardPrimes.P569.D2

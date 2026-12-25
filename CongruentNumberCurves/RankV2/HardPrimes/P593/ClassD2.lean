/-
Copyright 2026 Joel Cruz Cabrera.
Released under the Creative Commons Attribution-ShareAlike 4.0 International License (CC BY-SA 4.0), see LICENSE.
-/
module

public import CongruentNumberCurves.RankV2.SecondDescent
public import CongruentNumberCurves.RankV2.HardPrimes.CheckD2
public import CongruentNumberCurves.RankV2.HardPrimes.P593.ClassLemma

/-!
# The class `d = 2` of `E′ : Y² = X³ + 4·593²·X` (written by `gen_d2.py`)

`N² = 2·M⁴ + 2·593²·e⁴` has no solution with `M, e` coprime. `reduce` with `(r, s) = (1, 1)` and `m = 593` leaves the
cases A `(t₁, t₂) = (-1, -593)` and B `(-593, -1)`. In each case a rational tangent of `t₁·M² = q1` and a Gaussian
tangent of `t₁·M² + i·t₂·e² = (1 + i)(a + bi)²` give square classes (`classZ`, `classG`); their degenerate points are
excluded by hand, and `CheckD2.no_point2` refutes the rest modulo `593²` with the kernel check `chkBase`.
-/

@[expose] public section

namespace CongruentNumberCurves.RankV2.HardPrimes.P593.D2

open CongruentNumberCurves.RankV2.SecondDescent CongruentNumberCurves.RankV2.HardPrimes

/-- The squares modulo `593`. -/
def qrm : Nat := 26531585403760249367901020752320831185920134413052066343735978545368784909141530939150834513400712752523716428207037407073873665373384070409344586705652897174008406990993960698646

theorem qrMul : qrMulOk 593 qrm = true := by decide +kernel

theorem qrSq : qrSqOk 593 qrm = true := by decide +kernel

/-- `jj² ≡ -1 (mod 593²)`, `23 + 8·jj ≡ 0 (mod 593)`. -/
def jj : Int := 123267

theorem hj : (((593 * 593 : Nat)) : Int) ∣ jj * jj + 1 := ⟨43210, by norm_num [jj]⟩

theorem kg_ne : ∀ x : clCV, cl_kg x ≠ 0 := by decide +kernel

/-- The Gaussian value of a form. -/
def gv (F : GForm) (M e a b : Int) : GaussianInt := ⟨F.re M e a b, F.im M e a b⟩

/-- Field width of the tables. -/
def W : Nat := 10

/-- A square root modulo `593` of every nonzero square, in fields of `W` bits. -/
def sqT : Nat := 96715210145650768965158898565180678852304786645080181771225176240503071456883509869565079761290760083866809664978472303208002869161088880950079958359349920968248511337752313218964862398959813388810773895139461585858808890501094594263596491615154278795344090413264845961760303460534295238513408276524458429884755972583637737413432512008837788345904456229243347852256531005173550683761136094390053642961400147146503663835132766225744016592399338260258527466453645954370027897289050828241158135145827911016363671291896899670466175737171287900058636522045023856117464187160772672511813780659280024273694224354663074225002301181707574488963074604944666358235362505611152906436590519809592005062225065259136148530397681098176190322264896293964034355505462845918735168764047703287638016779006923435901306138284635003571736426635861896565156515822138958325122964331590284457582323760736967881919351121333933086098377524741186964369857499388319793628396870571049790245994290374860930062815831347003306455688282819369206672097478438486306183392996249374364257473105034186958820644215665483457069848902295848889106908962858708828909159700266390587610850089768003199604342111068261464351769393727174071547843635646978727772042873052812955945040083047468923118408014955943486335118746181325858729579692694451817540424742175865174874789065420487248428126618195970826731903215999596258061237971516975619663339743954886431309440402802123915797566326935553197325481499322273195380286768068391915870141135890398711615599407995110992088453853362312229096544524132063199619271496756160346783492429388974592183901556442082606924240516713837494372022501177001447102668452550260196944233036633537458163157252664143865947885591555595462706802186024064532062482195716218810773680860174187189823240266057778176

theorem sqT_ok : sqTabOk 593 qrm sqT W = true := by decide +kernel

/-- The inverse modulo `593` of every nonzero residue, in fields of `W` bits. -/
def invT : Nat := 741495158847225693678127580182030579634179542463166873698159276540719424255345457510845584907680172989625985735870090723044392676662617996841961409034087391347793010580167561627778192083040139662537084832767450148768481152458920118422154265149676774572289754178009396449623949852495027833918489809626410809966884009574573820494430964217063328374578947481677266253407187438411871609663307117879829301672404108760780310917591441991309474248311890527518014268786058543416807074009603194979909326438508690368499774104817056045088600737976258194767199679171975891360354488850179748707039204321743878449472434614216426712913737614773732953783500027798677940451282268139077138884949457229764549129391782074173286072573038933875922511564007430000486214841874815626721883273260741156005428030470356113449563113193952135376777635350187332548518131573732310146073896776880192086348609493490372171035214886323958994397898257210818904352072042768267516969473976162278118422707353724564115784499857552662689590628354505812178702175523212212071531357867457218222929869114160952206159904905459238750763226001132965752343657992731146015524114370864649336182518305723064993360797806423525097572178030781228508015990208657635545873468919827319468919710090992666620379224668399445167325277329539825695610640790626896573344589570996361919759841586863342845451616239495797562849789178616501021863169930682580546453730520821620985956765716717397742522865898795437160686354423476451087163258461771883240026654736503805906647108277678558836078281460395366775420913918051595884642065295133624298543939852383801102534739479973786997965619739626195969628580427515318744058964606663396143015607689493508416009661730333211948256929485489420233890471355839889469142662699605957284689317843370044909223636301520045056

theorem invT_ok : invOk 593 invT W = true := by decide +kernel


/-! ## From the 12 cases of `reduce` to two -/

theorem q1_rot (r s a b : Int) : q1 r s b (-a) = -q1 r s a b := by unfold q1; ring

theorem q2_rot (r s a b : Int) : q2 r s b (-a) = -q2 r s a b := by unfold q2; ring

/-- n = 593, d = 2, G = 1, t = 2: no points modulo 2^3. -/
theorem e_case_593_2_G1_t2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 2 * (M * M) = 1 * q1 1 1 a b) (h2 : 1186 * (e * e) = 1 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 3) (AU := 4) (AZ := 1) (BA := 5) (BU := 4)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 593, d = 2, G = 1, t = (-2): no points modulo 2^3. -/
theorem e_case_593_2_G1_tm2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-2) * (M * M) = 1 * q1 1 1 a b) (h2 : (-1186) * (e * e) = 1 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 3) (AU := 64) (AZ := 1) (BA := 65) (BU := 64)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 593, d = 2, G = 1, t = 4: no points modulo 2^2. -/
theorem e_case_593_2_G1_t4 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 4 * (M * M) = 1 * q1 1 1 a b) (h2 : 2372 * (e * e) = 1 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 1) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 593, d = 2, G = 1, t = (-4): no points modulo 2^2. -/
theorem e_case_593_2_G1_tm4 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-4) * (M * M) = 1 * q1 1 1 a b) (h2 : (-2372) * (e * e) = 1 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 1) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 593, d = 2, G = 593, t = 2: no points modulo 2^3. -/
theorem e_case_593_2_G593_t2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 2 * (M * M) = 593 * q1 1 1 a b) (h2 : 1186 * (e * e) = 593 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 3) (AU := 4) (AZ := 1) (BA := 5) (BU := 4)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 593, d = 2, G = 593, t = (-2): no points modulo 2^3. -/
theorem e_case_593_2_G593_tm2 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-2) * (M * M) = 593 * q1 1 1 a b) (h2 : (-1186) * (e * e) = 593 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 3) (AU := 64) (AZ := 1) (BA := 65) (BU := 64)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 593, d = 2, G = 593, t = 4: no points modulo 2^2. -/
theorem e_case_593_2_G593_t4 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : 4 * (M * M) = 593 * q1 1 1 a b) (h2 : 2372 * (e * e) = 593 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 1) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

/-- n = 593, d = 2, G = 593, t = (-4): no points modulo 2^2. -/
theorem e_case_593_2_G593_tm4 (a b M e : Int) (hab : ¬(((2 : Nat) : Int) ∣ a ∧ ((2 : Nat) : Int) ∣ b))
    (hMe : ¬(((2 : Nat) : Int) ∣ M ∧ ((2 : Nat) : Int) ∣ e))
    (h1 : (-4) * (M * M) = 593 * q1 1 1 a b) (h2 : (-2372) * (e * e) = 593 * q2 1 1 a b) : False :=
  no_points_normalized (p := 2) (k := 2) (AU := 1) (AZ := 1) (BA := 1) (BU := 1)
    (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) a b M e hab hMe h1 h2

theorem reduce2 {M e N : ℤ} (hMe : IsCoprime M e)
    (hN : N * N = 2 * (M * M * (M * M)) + 2 * (593 * 593) * (e * e * (e * e))) :
    ∃ a b : ℤ, IsCoprime a b ∧
      ((-1 * M * M = q1 1 1 a b ∧ -593 * e * e = q2 1 1 a b) ∨
       (-1 * M * M = 593 * q1 1 1 a b ∧ -593 * e * e = 593 * q2 1 1 a b)) := by
  obtain ⟨a, b, G, t, hab, hG, hGm, -, htd, h1, h2⟩ :=
    reduce (r := 1) (s := 1) (m := 593) (N := N) (by norm_num) (by norm_num) hMe
      (by linear_combination hN)
  obtain ⟨hGd, hGe⟩ := pos_divisor_cases (m := 593) hG (by exact_mod_cast hGm) (by norm_num)
  obtain ⟨htd', hte⟩ := divisor_cases (k := 4)
    (by have := htd; norm_num at this ⊢; exact this) (by norm_num)
  rw [show Nat.divisors 593 = {1, 593} from by decide +kernel] at hGd
  rw [show Nat.divisors 4 = {1, 2, 4} from by decide +kernel] at htd'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hGd htd'
  rcases hGd with hx | hx <;> rw [hx] at hGe <;> push_cast at hGe <;> subst hGe <;>
    rcases htd' with hy | hy | hy <;> rw [hy] at hte <;> push_cast at hte <;>
    rcases hte with rfl | rfl
  · exact ⟨b, -a, hab.symm.neg_right, Or.inl ⟨by rw [q1_rot]; linear_combination -h1,
      by rw [q2_rot]; linear_combination -h2⟩⟩
  · exact ⟨a, b, hab, Or.inl ⟨by linear_combination h1, by linear_combination h2⟩⟩
  · exact (e_case_593_2_G1_t2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_593_2_G1_tm2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_593_2_G1_t4 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_593_2_G1_tm4 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact ⟨b, -a, hab.symm.neg_right, Or.inr ⟨by rw [q1_rot]; linear_combination -h1,
      by rw [q2_rot]; linear_combination -h2⟩⟩
  · exact ⟨a, b, hab, Or.inr ⟨by linear_combination h1, by linear_combination h2⟩⟩
  · exact (e_case_593_2_G593_t2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_593_2_G593_tm2 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_593_2_G593_t4 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim
  · exact (e_case_593_2_G593_tm4 a b M e (not_both_dvd (p := 2) (by norm_num) hab)
      (not_both_dvd (p := 2) (by norm_num) hMe) (by linear_combination h1)
      (by linear_combination h2)).elim


/-! ## Case A: `-1·M² = q1(1, 1, a, b)`, `-593·e² = q2(1, 1, a, b)` -/

/-- The data of case A: rational tangent `T·S − 2·R² = 1·Q` (det 2), Gaussian tangent
`T·S − (-1 + 1i)·R² = 593·Q` (det 0 + 703298i), and the 16 allowed patterns. -/
def CA : D2C := ⟨-1, -593, true, (1, 1, 1), (-1, 1, 1), ⟨11, -20, 0, -593, 21, 3⟩, ⟨-20, -11, 593, 0, 3, -21⟩,
  522194440736971970281422507497503960548940364096791739207333879905747688189971122402822426253583575083481541799560301263511593320340489714832715535922699458489747500207959898525883181730987096579507803871324755627226397103473229638726391763089548120309091245243595486400018031121623347146876394885905411675171441535431483926302829156684458035178451468256626873651437895286399738977701485212379311994864916598402658897477103635695094663863263715656147393714992826314997131300356493930402031909297614876849531655668351632931434097545600446201646868694859957208179260820329589826694368821388567308649269144689956980666145441516875987903209034026319843703000067972284753403296739917049570185374253102182385566543350219544619908345202433282295895672385107711973406926937117154997604945393055941541881133766226339402776491562446714572365352968395704711734123709949452495863896489307228766476472748125405005691677147294862725953499556056259733939913310952773363929253174775039451824643591653252296727873898171380301359127437052528692510233895675128563363287053042893517522787463594442341434400029293442009375111690759721705138265717209490622975866887007967723706057568915964252586297923857480868703625511547947433810874017610059969036550145⟩

def RA : Int × Int × Int := (0, -1, 0)

def RGA : GForm := ⟨12, -9, 0, 0, -11, 20⟩

theorem tabA : ∀ κ ∈ cl_KL, ∀ x : clCV, ∀ f : Bool,
    (∀ c ∈ pattern 593 qrm jj f κ (cl_red (2 * κ)) (cl_kg x) (cl_kg (cl_redG (1, true, false, false) x)), c < 4) ∧
      bit CA.EM (idx (pattern 593 qrm jj f κ (cl_red (2 * κ)) (cl_kg x) (cl_kg (cl_redG (1, true, false, false) x))) 0) =
        true := by
  decide +kernel

theorem blkA_0 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 0 + k)) = true := by
  decide +kernel

theorem blkA_1 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 1 + k)) = true := by
  decide +kernel

theorem blkA_2 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 2 + k)) = true := by
  decide +kernel

theorem blkA_3 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 3 + k)) = true := by
  decide +kernel

theorem blkA_4 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 4 + k)) = true := by
  decide +kernel

theorem blkA_5 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 5 + k)) = true := by
  decide +kernel

theorem blkA_6 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 6 + k)) = true := by
  decide +kernel

theorem blkA_7 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 7 + k)) = true := by
  decide +kernel

theorem blkA_8 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 8 + k)) = true := by
  decide +kernel

theorem blkA_9 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 9 + k)) = true := by
  decide +kernel

theorem blkA_10 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 10 + k)) = true := by
  decide +kernel

theorem blkA_11 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 11 + k)) = true := by
  decide +kernel

theorem blkA_12 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 12 + k)) = true := by
  decide +kernel

theorem blkA_13 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 13 + k)) = true := by
  decide +kernel

theorem blkA_14 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 14 + k)) = true := by
  decide +kernel

theorem blkA_15 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 15 + k)) = true := by
  decide +kernel

theorem blkA_16 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 16 + k)) = true := by
  decide +kernel

theorem blkA_17 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 17 + k)) = true := by
  decide +kernel

theorem blkA_18 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 18 + k)) = true := by
  decide +kernel

theorem blkA_19 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 19 + k)) = true := by
  decide +kernel

theorem blkA_20 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 20 + k)) = true := by
  decide +kernel

theorem blkA_21 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 21 + k)) = true := by
  decide +kernel

theorem blkA_22 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 22 + k)) = true := by
  decide +kernel

theorem blkA_23 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 23 + k)) = true := by
  decide +kernel

theorem blkA_24 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 24 + k)) = true := by
  decide +kernel

theorem blkA_25 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 25 + k)) = true := by
  decide +kernel

theorem blkA_26 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 26 + k)) = true := by
  decide +kernel

theorem blkA_27 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 27 + k)) = true := by
  decide +kernel

theorem blkA_28 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 28 + k)) = true := by
  decide +kernel

theorem blkA_29 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 29 + k)) = true := by
  decide +kernel

theorem blkA_30 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 30 + k)) = true := by
  decide +kernel

theorem blkA_31 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 31 + k)) = true := by
  decide +kernel

theorem blkA_32 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 32 + k)) = true := by
  decide +kernel

theorem blkA_33 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 33 + k)) = true := by
  decide +kernel

theorem blkA_34 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 34 + k)) = true := by
  decide +kernel

theorem blkA_35 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 35 + k)) = true := by
  decide +kernel

theorem blkA_36 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 36 + k)) = true := by
  decide +kernel

theorem blkA_37 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CA (16 * 37 + k)) = true := by
  decide +kernel

theorem chkA : ∀ i < 593 + 1, chkBase 593 qrm jj sqT invT W CA i = true :=
  all_of_blocks (B := 16) (n := 38) (by norm_num) (by
    intro m hm
    interval_cases m
    exacts [blkA_0, blkA_1, blkA_2, blkA_3, blkA_4, blkA_5, blkA_6, blkA_7, blkA_8, blkA_9, blkA_10, blkA_11, blkA_12, blkA_13, blkA_14, blkA_15, blkA_16, blkA_17, blkA_18, blkA_19, blkA_20, blkA_21, blkA_22, blkA_23, blkA_24, blkA_25, blkA_26, blkA_27, blkA_28, blkA_29, blkA_30, blkA_31, blkA_32, blkA_33, blkA_34, blkA_35, blkA_36, blkA_37])

theorem caseA {a b M e : ℤ} (hab : IsCoprime a b) (hMe : IsCoprime M e) (h1 : -1 * M * M = q1 1 1 a b)
    (h2 : -593 * e * e = q2 1 1 a b) : False := by
  have hidA : (1 : ℤ) * (-1 * M * M - q1 1 1 a b) =
      lin CA.TA M a b * lin CA.SA M a b - 2 * (lin RA M a b * lin RA M a b) := by
    simp only [CA, RA, lin, q1]; ring
  have hTSA : lin CA.TA M a b * lin CA.SA M a b = 2 * (lin RA M a b * lin RA M a b) := by
    rw [sub_eq_zero.mpr h1, mul_zero] at hidA; linear_combination -hidA
  have hidG : (593 : GaussianInt) * ⟨-1 * M * M - q1 1 1 a b, -593 * e * e - q2 1 1 a b⟩ =
      gv CA.TG M e a b * gv CA.SG M e a b - ⟨-1, 1⟩ * (gv RGA M e a b * gv RGA M e a b) := by
    apply Zsqrtd.ext <;> simp [CA, RGA, gv, GForm.re, GForm.im, q1, q2] <;> ring
  have hTSG : gv CA.TG M e a b * gv CA.SG M e a b =
      cl_kg (1, true, false, false) * (gv RGA M e a b * gv RGA M e a b) := by
    have hQ : (⟨-1 * M * M - q1 1 1 a b, -593 * e * e - q2 1 1 a b⟩ : GaussianInt) = 0 := by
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
    have e2 : (-593 : ℤ) * (e * e) = -1 := by
      unfold q2 at h2; linear_combination h2 + haa - hbb + 2 * hab'
    have := e2
    generalize e * e = X at this
    omega
  obtain ⟨κ, u, v, hκ, hu, hv⟩ := classZ (c := 2) (by decide +kernel) hT0 hTSA
    (cd_genZ (k := 1) (D := 2) hab ⟨593, by norm_num⟩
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
    (cd_genGk (k := 2) (D := ⟨0, 703298⟩) hMe ⟨⟨0, -2⟩, by decide +kernel⟩
      ⟨⟨-6523, 11860⟩, ⟨-11860, -6523⟩, ⟨-24906, -3558⟩, by apply Zsqrtd.ext <;> simp [CA, RGA, gv, GForm.re, GForm.im] <;> ring⟩
      ⟨⟨-593, 0⟩, ⟨0, 593⟩, ⟨0, 0⟩, by apply Zsqrtd.ext <;> simp [CA, RGA, gv, GForm.re, GForm.im] <;> ring⟩)
  exact no_point2 (p := 593) (qrm := qrm) (j := jj) (C := CA) (by norm_num) (by norm_num) qrMul qrSq sqT_ok invT_ok hj chkA
    (by decide +kernel) hab hMe h1 h2 hu hv hγ hδ (tabA κ hκ x)


/-! ## Case B: `-593·M² = q1(1, 1, a, b)`, `-1·e² = q2(1, 1, a, b)` -/

/-- The data of case B: rational tangent `T·S − 2·R² = 593·Q` (det 703298), Gaussian tangent
`T·S − (-1 + 1i)·R² = 593·Q` (det 0 + 703298i), and the 16 allowed patterns. -/
def CB : D2C := ⟨-593, -1, false, (593, 17, 25), (-593, 17, 25), ⟨0, 593, 11, 20, -21, 3⟩, ⟨0, 593, -11, -20, 21, -3⟩,
  522194440736971970281422507497503960548940364096791739207333879905747688189971122402822426253583575083481541799560301263511593320340489714832715535922699458489747500207959898525883181730987096579507803871324755627226397103473229638726391763089548120309091245243595486400018031121623347146876394885905411675171441535431483926302829156684458035178451468256626873651437895286399738977701485212379311994864916598402658897477103635695094663863263715656147393714992826314997131300356493930402031909297614876849531655668351632931434097545600446201646868694859957208179260820329589826694368821388567308649269144689956980666145441516875987903209034026319843703000067972284753403296739917049570185374253102182385566543350219544619908345202433282295895672385107711973406926937117154997604945393055941541881133766226339402776491562446714572365352968395704711734123709949452495863896489307228766476472748125405005691677147294862725953499556056259733939913310952773363929253174775039451824643591653252296727873898171380301359127437052528692510233895675128563363287053042893517522787463594442341434400029293442009375111690759721705138265717209490622975866887007967723706057568915964252586297923857480868703625511547947433810874017610059969036550145⟩

def RB : Int × Int × Int := (0, -21, 4)

def RGB : GForm := ⟨0, 0, -9, 12, -20, 11⟩

theorem tabB : ∀ κ ∈ cl_KL, ∀ x : clCV, ∀ f : Bool,
    (∀ c ∈ pattern 593 qrm jj f κ (cl_red (2 * κ)) (cl_kg x) (cl_kg (cl_redG (1, true, false, false) x)), c < 4) ∧
      bit CB.EM (idx (pattern 593 qrm jj f κ (cl_red (2 * κ)) (cl_kg x) (cl_kg (cl_redG (1, true, false, false) x))) 0) =
        true := by
  decide +kernel

theorem blkB_0 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 0 + k)) = true := by
  decide +kernel

theorem blkB_1 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 1 + k)) = true := by
  decide +kernel

theorem blkB_2 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 2 + k)) = true := by
  decide +kernel

theorem blkB_3 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 3 + k)) = true := by
  decide +kernel

theorem blkB_4 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 4 + k)) = true := by
  decide +kernel

theorem blkB_5 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 5 + k)) = true := by
  decide +kernel

theorem blkB_6 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 6 + k)) = true := by
  decide +kernel

theorem blkB_7 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 7 + k)) = true := by
  decide +kernel

theorem blkB_8 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 8 + k)) = true := by
  decide +kernel

theorem blkB_9 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 9 + k)) = true := by
  decide +kernel

theorem blkB_10 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 10 + k)) = true := by
  decide +kernel

theorem blkB_11 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 11 + k)) = true := by
  decide +kernel

theorem blkB_12 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 12 + k)) = true := by
  decide +kernel

theorem blkB_13 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 13 + k)) = true := by
  decide +kernel

theorem blkB_14 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 14 + k)) = true := by
  decide +kernel

theorem blkB_15 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 15 + k)) = true := by
  decide +kernel

theorem blkB_16 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 16 + k)) = true := by
  decide +kernel

theorem blkB_17 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 17 + k)) = true := by
  decide +kernel

theorem blkB_18 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 18 + k)) = true := by
  decide +kernel

theorem blkB_19 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 19 + k)) = true := by
  decide +kernel

theorem blkB_20 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 20 + k)) = true := by
  decide +kernel

theorem blkB_21 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 21 + k)) = true := by
  decide +kernel

theorem blkB_22 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 22 + k)) = true := by
  decide +kernel

theorem blkB_23 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 23 + k)) = true := by
  decide +kernel

theorem blkB_24 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 24 + k)) = true := by
  decide +kernel

theorem blkB_25 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 25 + k)) = true := by
  decide +kernel

theorem blkB_26 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 26 + k)) = true := by
  decide +kernel

theorem blkB_27 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 27 + k)) = true := by
  decide +kernel

theorem blkB_28 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 28 + k)) = true := by
  decide +kernel

theorem blkB_29 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 29 + k)) = true := by
  decide +kernel

theorem blkB_30 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 30 + k)) = true := by
  decide +kernel

theorem blkB_31 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 31 + k)) = true := by
  decide +kernel

theorem blkB_32 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 32 + k)) = true := by
  decide +kernel

theorem blkB_33 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 33 + k)) = true := by
  decide +kernel

theorem blkB_34 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 34 + k)) = true := by
  decide +kernel

theorem blkB_35 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 35 + k)) = true := by
  decide +kernel

theorem blkB_36 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 36 + k)) = true := by
  decide +kernel

theorem blkB_37 : allBelow 16 (fun k => chkBase 593 qrm jj sqT invT W CB (16 * 37 + k)) = true := by
  decide +kernel

theorem chkB : ∀ i < 593 + 1, chkBase 593 qrm jj sqT invT W CB i = true :=
  all_of_blocks (B := 16) (n := 38) (by norm_num) (by
    intro m hm
    interval_cases m
    exacts [blkB_0, blkB_1, blkB_2, blkB_3, blkB_4, blkB_5, blkB_6, blkB_7, blkB_8, blkB_9, blkB_10, blkB_11, blkB_12, blkB_13, blkB_14, blkB_15, blkB_16, blkB_17, blkB_18, blkB_19, blkB_20, blkB_21, blkB_22, blkB_23, blkB_24, blkB_25, blkB_26, blkB_27, blkB_28, blkB_29, blkB_30, blkB_31, blkB_32, blkB_33, blkB_34, blkB_35, blkB_36, blkB_37])

theorem caseB {a b M e : ℤ} (hab : IsCoprime a b) (hMe : IsCoprime M e) (h1 : -593 * M * M = q1 1 1 a b)
    (h2 : -1 * e * e = q2 1 1 a b) : False := by
  have hidA : (593 : ℤ) * (-593 * M * M - q1 1 1 a b) =
      lin CB.TA M a b * lin CB.SA M a b - 2 * (lin RB M a b * lin RB M a b) := by
    simp only [CB, RB, lin, q1]; ring
  have hTSA : lin CB.TA M a b * lin CB.SA M a b = 2 * (lin RB M a b * lin RB M a b) := by
    rw [sub_eq_zero.mpr h1, mul_zero] at hidA; linear_combination -hidA
  have hidG : (593 : GaussianInt) * ⟨-593 * M * M - q1 1 1 a b, -1 * e * e - q2 1 1 a b⟩ =
      gv CB.TG M e a b * gv CB.SG M e a b - ⟨-1, 1⟩ * (gv RGB M e a b * gv RGB M e a b) := by
    apply Zsqrtd.ext <;> simp [CB, RGB, gv, GForm.re, GForm.im, q1, q2] <;> ring
  have hTSG : gv CB.TG M e a b * gv CB.SG M e a b =
      cl_kg (1, true, false, false) * (gv RGB M e a b * gv RGB M e a b) := by
    have hQ : (⟨-593 * M * M - q1 1 1 a b, -1 * e * e - q2 1 1 a b⟩ : GaussianInt) = 0 := by
      rw [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2]; rfl
    rw [hQ, mul_zero] at hidG
    rw [show cl_kg (1, true, false, false) = ⟨-1, 1⟩ by decide +kernel]
    linear_combination -hidG
  by_cases hT0 : lin CB.TA M a b = 0
  · -- `T = 0` forces `R = 0`: the point is `±(4, 21)`, where an equation fails
    have hR : lin RB M a b = 0 := by
      rw [hT0, zero_mul] at hTSA
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hTSA.symm).resolve_left (by norm_num))
    simp only [CB, RB, lin] at hT0 hR
    have hl : (21 : ℤ) * a = 4 * b := mul_left_cancel₀ (show (593 : ℤ) ≠ 0 by norm_num)
      (by linear_combination 0 * hT0 - 593 * hR)
    obtain ⟨haa, hbb, hab'⟩ := line_pt hab (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel)) hl
    have e1 : (-593 : ℤ) * (M * M) = -593 := by
      unfold q1 at h1; linear_combination h1 + haa - hbb - 2 * hab'
    have e2 : (-1 : ℤ) * (e * e) = -257 := by
      unfold q2 at h2; linear_combination h2 + haa - hbb + 2 * hab'
    have hX : e * e = 257 := by
      have := e2
      generalize e * e = X at this ⊢
      omega
    exact not_sq (k := 16) (by norm_num) (by norm_num) (by norm_num) hX
  obtain ⟨κ, u, v, hκ, hu, hv⟩ := classZ (c := 2) (by decide +kernel) hT0 hTSA
    (cd_genZ (k := 2) (D := 703298) hab ⟨2, by norm_num⟩
      ⟨2372, 2372, -29650, by simp only [CB, RB, lin]; ring⟩ ⟨12453, 12453, 20162, by simp only [CB, RB, lin]; ring⟩)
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
    (cd_genGk (k := 2) (D := ⟨0, 703298⟩) hMe ⟨⟨0, -2⟩, by decide +kernel⟩
      ⟨⟨593, 0⟩, ⟨593, 0⟩, ⟨0, 0⟩, by apply Zsqrtd.ext <;> simp [CB, RGB, gv, GForm.re, GForm.im] <;> ring⟩
      ⟨⟨6523, 11860⟩, ⟨-6523, -11860⟩, ⟨-3558, -24906⟩, by apply Zsqrtd.ext <;> simp [CB, RGB, gv, GForm.re, GForm.im] <;> ring⟩)
  exact no_point2 (p := 593) (qrm := qrm) (j := jj) (C := CB) (by norm_num) (by norm_num) qrMul qrSq sqT_ok invT_ok hj chkB
    (by decide +kernel) hab hMe h1 h2 hu hv hγ hδ (tabB κ hκ x)


/-! ## Assembly -/

/-- **The class `d = 2`.** `N² = 2·M⁴ + 2·593²·e⁴` has no solution with `M, e` coprime. -/
theorem no_quart_d2 {M e N : ℤ} (hMe : IsCoprime M e)
    (hN : N * N = 2 * (M * M * (M * M)) + 2 * (593 * 593) * (e * e * (e * e))) : False := by
  obtain ⟨a, b, hab, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := reduce2 hMe hN
  · exact caseA hab hMe h1 h2
  · have hpz : Prime (593 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    have hM : (593 : ℤ) ∣ M := by
      have : (593 : ℤ) ∣ M * M := ⟨-q1 1 1 a b, by linear_combination -h1⟩
      exact (hpz.dvd_mul.mp this).elim id id
    obtain ⟨M', rfl⟩ := hM
    have h1' : -593 * M' * M' = q1 1 1 a b :=
      mul_left_cancel₀ (show (593 : ℤ) ≠ 0 by norm_num) (by linear_combination h1)
    have h2' : -1 * e * e = q2 1 1 a b :=
      mul_left_cancel₀ (show (593 : ℤ) ≠ 0 by norm_num) (by linear_combination h2)
    exact caseB hab hMe.of_mul_left_right h1' h2'

end CongruentNumberCurves.RankV2.HardPrimes.P593.D2

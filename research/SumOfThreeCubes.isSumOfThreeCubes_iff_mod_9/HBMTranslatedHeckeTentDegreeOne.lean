import HBMTranslatedHeckeNonquadraticPrimePNT
import HBMTranslatedHeckePrimePowers

/-! Exact removal of composite rational norms in the prime-power sum.
The remaining pairs consist of residue-degree-one prime ideals with
exponent one. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeTentDegreeOne
open NumberField NumberField.Units Complex Finset Set HBMTranslatedIdealCounting
  HBMTranslatedHeckeEuler HBMTranslatedHeckeVonMangoldt HBMTranslatedHeckeTentPrimeSum
  HBMTranslatedHeckeUnitWindow HBMTranslatedHeckeTentMellin
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

def box (K : Type*) [Field K] [NumberField K] (N : ℕ) : Finset (Power K) :=
  (((below K N).subtype (fun I => I.val.IsMaximal)) ×ˢ (range N)).filter (fun v => height v≤N)

theorem mem_box (v : Power K) (N : ℕ) : v∈box K N ↔ height v≤N := by
  constructor
  · intro h;exact (mem_filter.1 h).2
  · intro h
    let n:=norm K v.1.val
    have n1 : 1<n := norm_gt_one v.1
    have p : n≤n^(v.2+1) := by
      simpa only [pow_one] using (pow_le_pow_right₀ (a:=n) n1.le (show 1≤v.2+1 by omega))
    have j : v.2<2^(v.2+1) := (Nat.lt_two_pow_self (n:=v.2)).trans_le (Nat.pow_le_pow_right (by omega : 0<2) (Nat.le_succ _))
    have e : 2^(v.2+1)≤n^(v.2+1) := Nat.pow_le_pow_left n1 _
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_subtype.2 ((mem_below _).2 (p.trans h)),mem_range.2 (j.trans_le (e.trans h))⟩,h⟩

def index : Power K ↪ (Ideal (𝓞 K)×ℕ) where
  toFun v := (v.1.val.val,v.2+1)
  inj' := by
    intro u v eq
    apply Prod.ext
    · exact Subtype.ext (Subtype.ext (congrArg Prod.fst eq))
    · exact Nat.add_right_cancel (congrArg Prod.snd eq)

theorem prime_height (v : Power K) : (height v).Prime ↔ v.2=0 ∧ (norm K v.1.val).Prime := by
  rcases v with ⟨P,k⟩;change (norm K P.val^(k+1)).Prime ↔ k=0 ∧ _
  constructor
  · intro p
    have n1 := norm_gt_one P
    have div := dvd_pow_self (norm K P.val) (Nat.succ_ne_zero k)
    have eq := (Nat.dvd_prime p).1 div
    have n := eq.resolve_left n1.ne'
    have k0 : k=0 := by
      by_contra! nk
      have lt := pow_lt_pow_right₀ n1 (show 1<k+1 by omega)
      rw [pow_one] at lt
      exact lt.ne n
    exact ⟨k0,by simpa [k0] using p⟩
  · rintro ⟨rfl,p⟩;simpa

def cutoff (X : ℝ) := ⌈Real.exp 1*X⌉₊
def amplitude (a : PrimeIdeals K→ℂ) (X : ℝ) (v : Power K) : ℂ :=
  (a v.1)^(v.2+1)*kernel (height v/X)
def degreeOne (a : PrimeIdeals K→ℂ) (X : ℝ) :=
  ∑ v∈(box K (cutoff X)).filter (fun v => (height v).Prime),coefficient a v*kernel (height v/X)

theorem off {X : ℝ} (xp : 0<X) (v : Power K) (out : v∉box K (cutoff X)) :
    kernel (height v/X)=0 := by
  have large : (cutoff X:ℝ)<height v := by exact_mod_cast lt_of_not_ge (mt (mem_box v _).2 out)
  have bound : Real.exp 1<height v/X := (lt_div_iff₀ xp).2 ((Nat.le_ceil _).trans_lt large)
  have h := Real.log_lt_log (Real.exp_pos _) bound
  rw [Real.log_exp] at h
  unfold kernel tent
  rw [max_eq_left (by linarith [le_abs_self (Real.log (height v/X))])];norm_num

theorem transfer (a : PrimeIdeals K→ℂ) (un : ∀ P,‖a P‖≤1) {X : ℝ} (xp : 0<X) :
    ‖primeSum a X-degreeOne a X‖≤((cutoff X).sqrt:ℝ)*Module.finrank ℚ K*Real.log (cutoff X) := by
  let N:=cutoff X
  let B:=box K N
  let bad:=B.filter (fun v => ¬(height v).Prime)
  let co (v : Power K) := coefficient a v*kernel (height v/X)
  have eq : primeSum a X-degreeOne a X=∑ v∈bad,co v := by
    rw [primeSum,tsum_eq_sum (s:=B) (fun v hv => by rw [off xp v hv,mul_zero]),degreeOne]
    have h := sum_filter_add_sum_filter_not B (fun v => (height v).Prime) co
    change _-_=_;linear_combination h.symm
  have Np : 0<N := Nat.ceil_pos.2 (mul_pos (Real.exp_pos _) xp)
  let ι:=index (K:=K)
  let U:=bad.map ι
  let phase (v : Ideal (𝓞 K)×ℕ) := if h : ∃ w : Power K,ι w=v then amplitude a X h.choose else 0
  have val (w : Power K) : phase (ι w)=amplitude a X w := by
    have h : ∃ V : Power K,ι V=ι w := ⟨w,rfl⟩
    dsimp only [phase]
    rw [dif_pos h,ι.injective h.choose_spec]
  have unit (w : Power K) : ‖amplitude a X w‖≤1 := by
    rw [amplitude,norm_mul,norm_pow,kernel,tent,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (le_max_left 0 (1-|Real.log (height w/X)|))]
    apply mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (un w.1)) (le_max_left _ _) (max_le zero_le_one (by linarith [abs_nonneg (Real.log (height w/X))]))
  have source (v : Ideal (𝓞 K)×ℕ) (hv : v∈U) : v.1.IsMaximal ∧ 0<v.2 ∧ v.1.absNorm^v.2≤N ∧ ¬(v.1.absNorm^v.2).Prime := by
    obtain ⟨w,hw,rfl⟩ := mem_map.1 hv
    exact ⟨w.1.property,Nat.succ_pos _,(mem_box w N).1 (mem_filter.1 hw).1,(mem_filter.1 hw).2⟩
  have h := HBMTranslatedHeckePrimePowers.contribution Np U source phase (fun v hv => by
    obtain ⟨w,_,rfl⟩ := mem_map.1 hv;rw [val];exact unit w)
  rw [eq]
  apply le_trans _ h
  apply le_of_eq;congr 1
  rw [Finset.sum_map]
  apply sum_congr rfl;intro w hw
  change _=phase (ι w)*(Real.log (norm K w.1.val):ℂ)
  rw [val];unfold amplitude co coefficient;ring

#print axioms prime_height
#print axioms transfer
end ThreeCubesResearch.HBMTranslatedHeckeTentDegreeOne

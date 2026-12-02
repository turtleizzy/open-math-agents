import HBMTranslatedPrimitive
import HBMTranslatedGridAbel

/-! Primitive-coordinate expansion in three dimensions, including zero
coordinates and signed boxes, and a count of large common-divisor fibers. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedPrimitiveTriples
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

abbrev Vec := Fin 3→ℤ
def content (v : Vec) := (v 0).natAbs.gcd ((v 1).natAbs.gcd (v 2).natAbs)

theorem dvd_iff (h : ℕ) (v : Vec) : h∣content v ↔ ∀ i,(h:ℤ)∣v i := by
  simp only [content,Nat.dvd_gcd_iff,←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  constructor
  · rintro ⟨a,b,c⟩ i
    fin_cases i <;> assumption
  · exact fun H => ⟨H 0,H 1,H 2⟩

theorem content_bounds {v : Vec} (nz : v≠0) {B : ℕ} (bv : ∀ i,(v i).natAbs≤B) :
    0<content v ∧ content v≤B := by
  have : ∃ i,v i≠0 := by simpa [funext_iff] using nz
  obtain ⟨i,hi⟩ := this
  have dv : (content v:ℤ)∣v i := (dvd_iff ..).1 (dvd_refl _) i
  have da := Int.natAbs_dvd_natAbs.2 dv
  simp only [Int.natAbs_natCast] at da
  have pos := Int.natAbs_pos.2 hi
  exact ⟨Nat.pos_of_dvd_of_pos da pos,(Nat.le_of_dvd pos da).trans (bv i)⟩

def smallWeight (D : ℕ) (v : Vec) : ℤ := ∑ h ∈ (content v).divisors.filter (fun h => h≤D),μ h

def remainder (D : ℕ) (v : Vec) : ℤ := ∑ h ∈ (content v).divisors.filter (fun h => D<h),μ h

theorem split (D : ℕ) (v : Vec) :
    (if content v=1 then (1:ℤ) else 0)=smallWeight D v+remainder D v := by
  have dirichlet (n : ℕ) : ∑ g ∈ n.divisors,μ g=if n=1 then 1 else 0 := by
    rw [←coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
  rw [←dirichlet,smallWeight,remainder,←sum_union]
  · congr 1
    ext h
    by_cases e : h≤D <;> simp [e,show D<h ↔ ¬h≤D from lt_iff_not_ge]
  · apply disjoint_left.2
    intro h h1 h2
    exact (Nat.not_lt_of_ge (mem_filter.1 h1).2) (mem_filter.1 h2).2

theorem small_expansion (D : ℕ) (v : Vec) (nz : content v≠0) :
    smallWeight D v=∑ h ∈ Icc 1 D,if (h:ℕ)∣content v then μ h else 0 := by
  rw [smallWeight,←sum_filter]
  congr 1
  ext h
  simp only [mem_filter,Nat.mem_divisors,mem_Icc]
  exact ⟨fun h' => ⟨⟨Nat.pos_of_dvd_of_pos h'.1.1 (Nat.pos_of_ne_zero nz),h'.2⟩,h'.1.1⟩,
    fun h' => ⟨⟨h'.2,nz⟩,h'.1.2⟩⟩

theorem remainder_bound (D : ℕ) (v : Vec) :
    (remainder D v).natAbs ≤ if D<content v then (content v).divisors.card else 0 := by
  by_cases gt : D<content v
  · rw [if_pos gt]
    let s := (content v).divisors.filter fun h => D<h
    have m (h : ℕ) : |μ h|≤1 := abs_moebius_le_one
    have b : |remainder D v|≤(s.card:ℤ) := by
      change |∑ h ∈ s,μ h|≤_
      exact (abs_sum_le_sum_abs ..).trans (by simpa using sum_le_sum (s:=s) (fun h _ => m h))
    rw [←Int.natCast_natAbs] at b
    exact (show (remainder D v).natAbs ≤ s.card by exact_mod_cast b).trans (card_filter_le ..)
  · rw [if_neg gt]
    have e : (content v).divisors.filter (fun h => D<h)=∅ := eq_empty_iff_forall_notMem.2 (by
      intro h hh
      obtain ⟨ha,hb⟩ := mem_filter.1 hh
      have dp := (Nat.mem_divisors.1 ha).2
      have le := Nat.le_of_dvd (Nat.pos_of_ne_zero dp) (Nat.mem_divisors.1 ha).1
      omega)
    simp [remainder,e]

theorem box_count (U : Finset Vec) {h B : ℕ} (hp : 0<h)
    (bv : ∀ v∈U,∀ i,(v i).natAbs≤B) (dv : ∀ v∈U,h∣content v) :
    U.card≤(2*(B/h)+1)^3 := by
  classical
  let t := B/h
  let z (v : Vec) (i : Fin 3) := v i/(h:ℤ)
  have recover {v} (hv : v∈U) (i) : (h:ℤ)*z v i=v i := Int.mul_ediv_cancel' ((dvd_iff ..).1 (dv _ hv) i)
  have bnd {v} (hv : v∈U) (i) : |z v i|≤(t:ℤ) := by
    rw [←Int.natCast_natAbs]
    have e := congrArg Int.natAbs (recover hv i)
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at e
    exact_mod_cast (Nat.le_div_iff_mul_le hp).2 (by rw [Nat.mul_comm,e];exact bv _ hv i)
  let key (v : Vec) (i : Fin 3) := (z v i+(t:ℤ)).toNat
  have co {v} (hv : v∈U) (i) : (key v i:ℤ)=z v i+t := by
    apply Int.toNat_of_nonneg
    have H := (abs_le.1 (bnd hv i)).1
    omega
  let F := Fintype.piFinset fun (_ : Fin 3) => range (2*t+1)
  have into (v) (hv : v∈U) : key v∈F := by
    apply Fintype.mem_piFinset.2
    intro i
    apply mem_range.2
    have e := co hv i
    have H := (abs_le.1 (bnd hv i)).2
    omega
  have inj : Set.InjOn key (U:Set Vec) := by
    intro v hv w hw eq
    funext i
    have s := congrArg ((↑) : ℕ→ℤ) (congrFun eq i)
    rw [co hv i,co hw i] at s
    exact (recover hv i).symm.trans ((congrArg (fun x : ℤ => (h:ℤ)*x) (add_right_cancel s)).trans (recover hw i))
  exact (card_le_card_of_injOn key into inj).trans_eq (by simp [F,t])
#print axioms split
#print axioms box_count
end ThreeCubesResearch.HBMTranslatedPrimitiveTriples

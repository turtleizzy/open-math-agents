import Dec27GEOrbitPair
import Dec27GEOrbitCRT

/-! A single positive slope for all prescribed prime tests, independent
of the size requested in the second stage. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit

def weight (n : ℤ) (M : ℕ) : ℕ := 6*n.natAbs*(n^2-1).natAbs*M

def Aligned (n : ℤ) (M : ℕ) (a e p u : ℤ) : Prop :=
  ∀ (q : ℕ), q.Prime → q∣weight n M →
    p ≡ e [ZMOD (q:ℤ)^4] ∧ u ≡ n-(a^3+1)*e [ZMOD (q:ℤ)^4]

variable {n a e p u : ℤ} {M : ℕ}

theorem sign_exists (h4 : n%9≠4) (h5 : n%9≠5) :
    ∃ e : ℤ, (e=1 ∨ e= -1) ∧ Admissible (n*e) := by
  by_cases h : Admissible n
  · exact ⟨1,Or.inl rfl,by simpa using h⟩
  refine ⟨-1,Or.inr rfl,?_⟩
  rw [mul_neg_one]
  unfold Admissible at *
  omega

theorem family (hn : 1<n) (hm : 0<M) (he : e=1 ∨ e= -1) (hN : Admissible (n*e)) :
    ∃ a : ℤ, 4≤a ∧ Across (weight n M) (n*e) a ∧ ∀ H : ℤ, 0≤H →
      ∃ (r : State ℤ) (p u : ℤ) (K L : ℕ),
        Anchored n (a^3+1) e H p u r K L ∧ Aligned n M a e p u := by
  let w := e*(n^2-1)
  let P := weight n M
  have n2 : 0<n^2-1 := by nlinarith
  have wp : w.natAbs=(n^2-1).natAbs := by rcases he with rfl|rfl <;> simp only [w,one_mul,neg_mul,Int.natAbs_neg]
  have hw : w≠0 := Int.natAbs_ne_zero.mp (by rw [wp];exact Int.natAbs_ne_zero.mpr n2.ne')
  have ew : e*w=n^2-1 := by rcases he with rfl|rfl <;> simp [w]
  have wp' : (w:ℤ)∣(P:ℤ) := by
    have h : w.natAbs∣P := by
      rw [wp]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact Int.dvd_natAbs_self.trans (Int.ofNat_dvd.mpr h)
  have hp : 0<P := by
    unfold P weight
    have one : 0<n.natAbs := Int.natAbs_pos.mpr (by omega)
    have two : 0<(n^2-1).natAbs := Int.natAbs_pos.mpr n2.ne'
    positivity
  obtain ⟨a,h,all⟩ := select hN hp (3*|w| +4)
  have ha : 4≤a := by linarith only [h,abs_nonneg w]
  let B := a^3+1
  have ba : a≤B := by
    unfold B
    nlinarith only [ha,mul_nonneg (show 0≤a-1 by omega) (sq_nonneg a),sq_nonneg (a-1)]
  have nb : B≤B*n^3 := le_mul_of_one_le_right (by omega)
    (by have : 0<n^3 := by positivity
        omega)
  have big : 3*|w| +2<B*n^3 := by omega
  have hb : 4≤B*n^3 := by omega
  have cb : IsCoprime (P:ℤ) B := all.coprime
  obtain ⟨K,hk,kn,kp,cover⟩ := trim hp n
  have kb : IsCoprime (K:ℤ) B := by
    have m : (K:ℤ)∣(P:ℤ)^4 := by exact_mod_cast kp
    exact (show IsCoprime ((P:ℤ)^4) B from cb.pow_left).of_isCoprime_of_dvd_left m
  have ck : IsCoprime (K:ℤ) (n^2*(B*n^3)) :=
    kn.pow_right.mul_right (kb.mul_right kn.pow_right)
  have wn : IsCoprime w n := ⟨-e,n,by linear_combination -ew⟩
  have cw : IsCoprime w (n^2*(B*n^3)) :=
    wn.pow_right.mul_right ((cb.of_isCoprime_of_dvd_left wp').mul_right wn.pow_right)
  let L := (n^4).natAbs
  have el : (L:ℤ)=n^4 := by unfold L;rw [Int.natCast_natAbs,abs_of_pos (by positivity)]
  have hl : 0<L := by have : 0<n^4 := by positivity
                      omega
  have dz : (L:ℤ)∣n^2*(B*n^3) := ⟨B*n,by rw [el];ring⟩
  have uz : IsCoprime w (L:ℤ) := by rw [el];exact wn.pow_right
  refine ⟨a,ha,all,?_⟩
  intro H hh
  obtain ⟨r,p,u,t⟩ := anchored hn hb big he hw ew hk hl ck cw dz uz hh
  refine ⟨r,p,u,K,L,t,?_⟩
  intro q pr dq
  by_cases d : (q:ℤ)∣n
  · have dv : (q:ℤ)^4∣(L:ℤ) := by rw [el];exact pow_dvd_pow_of_dvd d 4
    exact ⟨t.pL.of_dvd dv,t.uL.of_dvd dv⟩
  have dv : (q:ℤ)^4∣(K:ℤ) := by exact_mod_cast cover q pr dq d
  exact ⟨t.pK.of_dvd dv,t.uK.of_dvd dv⟩

#print axioms family
end ThreeCubesResearch.GURec.State.Shift.Orbit

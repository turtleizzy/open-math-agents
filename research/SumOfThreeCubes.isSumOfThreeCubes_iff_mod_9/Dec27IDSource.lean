import Dec27IDLog

/-! Given a positive integer n, there are arbitrarily large primes c
with a positive cube root S of n, S ≡ n modulo 3, as small as desired
as a proportion of c. The roots may also be required to be large. -/

namespace ThreeCubesResearch.ID
open Finset Filter

private theorem clean_progression (n b a α δ N L : ℕ)
    (hδ : n + δ = b^3) (hδ' : 0 < δ) (hα : 0 < α)
    (ha : a = α*δ) (ha' : 3*n*a ∣ α^2)
    (hN : 0 < N) (hL : b+2*a ≤ L) :
    ∃ A : ℕ → ℕ, Sample n (↑(b+a*N)) a A N ((L*N)^3) ∧
      ∀ i ∈ range N, N^3 ≤ A i := by
  let S (i : ℕ) := b+a*N+a*i
  let A (i : ℕ) := 1+α*(N+i)*(S i^2+S i*b+b^2)
  have hbase (i : ℕ) : n + δ*A i = S i^3 := by
    have hh : S i = b+α*δ*(N+i) := by unfold S;rw [ha];ring
    unfold A
    rw [hh,show n+δ*(1+α*(N+i)*((b+α*δ*(N+i))^2+
      (b+α*δ*(N+i))*b+b^2))=n+δ+
      δ*α*(N+i)*((b+α*δ*(N+i))^2+(b+α*δ*(N+i))*b+b^2) by ring,hδ]
    ring
  have hmin (i : ℕ) : N^3 ≤ A i := by
    have ha0 : 0 < a := by rw [ha];positivity
    have hS : N ≤ S i := (Nat.le_mul_of_pos_left _ ha0).trans (by unfold S;omega)
    have h1 : N ≤ α*(N+i) := (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hα)
    have h2 : N^2 ≤ S i^2+S i*b+b^2 := (Nat.pow_le_pow_left hS _).trans (by omega)
    rw [show N^3=N*N^2 by ring]
    exact (Nat.mul_le_mul h1 h2).trans (Nat.le_add_left _ _)
  refine ⟨A,⟨?_,?_,?_⟩,fun i _ => hmin i⟩
  · intro i hi
    have he : S i ≤ L*N := by
      calc
        _ ≤ b*N+a*N+a*N := Nat.add_le_add
          (Nat.add_le_add_right (Nat.le_mul_of_pos_right b hN) _) (Nat.mul_le_mul_left a (mem_range.mp hi).le)
        _ = (b+2*a)*N := by ring
        _ ≤ _ := Nat.mul_le_mul_right N hL
    refine ⟨ne_of_gt ((pow_pos hN 3).trans_le (hmin i)),?_⟩
    exact (Nat.le_mul_of_pos_left _ hδ').trans ((Nat.le_add_left _ _).trans
      ((hbase i).le.trans (Nat.pow_le_pow_left he _)))
  · intro i _
    refine ⟨(δ:ℤ),?_⟩
    have hb : (n:ℤ)+(δ:ℤ)*(A i:ℤ)=((S i:ℕ):ℤ)^3 := by exact_mod_cast hbase i
    unfold S at hb
    rw [Nat.cast_add (b+a*N) (a*i),Nat.cast_mul a i] at hb
    linarith only [hb]
  intro p hp i _ hd hbad
  have hbad' : p ∣ 3*n*a := by exact_mod_cast hbad
  have hα' := hp.dvd_of_dvd_pow (dvd_trans hbad' ha')
  apply hp.not_dvd_one
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left hα' (N+i)) (S i^2+S i*b+b^2))).mpr hd

theorem small_cube_root_mod {n b : ℕ} (hn : 0 < n) (hb : n < b) (R M D : ℕ) (hD : 0 < D) :
    ∃ S c : ℕ, M < S ∧ n < S ∧ R*S < c ∧ c.Prime ∧
      S ≡ b [MOD D] ∧ (c:ℤ) ∣ (S:ℤ)^3 - n := by
  let δ := b^3-n
  let α := 3*n*δ*D
  let a := α*δ
  let L := (R+1)*(b+2*a)
  have hbg : n < b^3 := hb.trans_le (Nat.le_self_pow (by decide) b)
  have hδ : n+δ=b^3 := Nat.add_sub_of_le hbg.le
  have hδ' : 0 < δ := Nat.sub_pos_of_lt hbg
  have hα : 0 < α := by unfold α;positivity
  have ha : 0 < a := by unfold a;positivity
  have hL : 0 < L := by unfold L;positivity
  obtain ⟨N,hmargin,hN⟩ := ((with_margin L hL).and (eventually_gt_atTop M)).exists
  have hN' : 0 < N := by omega
  obtain ⟨A,h,hlo⟩ := clean_progression n b a α δ N L hδ hδ' hα rfl
    (by refine ⟨D,?_⟩;unfold a α;ring) hN' (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  obtain ⟨c,hc,hc',i,hi,hdi⟩ := h.large_factor (by positivity) hlo
    (Nat.le_mul_of_pos_left _ hL) hmargin
  let S := b+a*N+a*i
  have hS : b+N ≤ S := by
    have := Nat.le_mul_of_pos_left N ha
    unfold S
    omega
  have hmax : S ≤ (b+2*a)*N := by
    calc
      _ ≤ b*N+a*N+a*N := Nat.add_le_add
        (Nat.add_le_add_right (Nat.le_mul_of_pos_right b hN') _) (Nat.mul_le_mul_left a (mem_range.mp hi).le)
      _ = _ := by ring
  refine ⟨S,c,by omega,by omega,?_,hc,?_,?_⟩
  · apply lt_of_le_of_lt _ hc'
    rw [show L*N=(R+1)*((b+2*a)*N) by unfold L;ring]
    exact Nat.mul_le_mul (Nat.le_succ _) hmax
  · have hS' : S=b+D*(3*n*δ*δ*N+3*n*δ*δ*i) := by unfold S a α;ring
    rw [hS']
    rw [Nat.ModEq, Nat.add_mul_mod_self_left]
  have hd := dvd_trans (show (c:ℤ) ∣ (A i:ℤ) by exact_mod_cast hdi) (h.div i hi)
  unfold S
  rw [Nat.cast_add,Nat.cast_mul a i]
  exact hd

theorem small_cube_root {n : ℕ} (hn : 0 < n) (R M : ℕ) :
    ∃ S c : ℕ, M < S ∧ n < S ∧ R*S < c ∧ c.Prime ∧
      S ≡ n [MOD 3] ∧ (c:ℤ) ∣ (S:ℤ)^3 - n := by
  obtain ⟨S,c,h1,h2,h3,h4,h5,h6⟩ := small_cube_root_mod hn
    (show n<n+3 by omega) R M 3 (by decide)
  exact ⟨S,c,h1,h2,h3,h4,h5.trans (by unfold Nat.ModEq;omega),h6⟩

#print axioms small_cube_root
end ThreeCubesResearch.ID

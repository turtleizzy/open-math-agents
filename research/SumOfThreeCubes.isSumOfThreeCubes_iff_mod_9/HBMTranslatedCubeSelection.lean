import HBMTranslatedBoundaryIncidence

/-! The partition-and-selection arithmetic preceding HBM (4.16).
There are O(T⁶) product cubes and O(T⁵) boundary cubes. Summing their
individual congruence costs over the actual moving short divisor interval
and taking T=Y² gives the boundary cost XV/Y and multiplier Y¹⁴. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedCubeSelection
open Finset
open scoped Classical

def block (a Δ T : ℕ) := Ioc (a*Δ/T) ((a+1)*Δ/T)

theorem lower {a Δ T d : ℕ} (tp : 0<T) (at' : T≤a) (hd : d∈block a Δ T) : Δ≤d := by
  have lo := (mem_Ioc.1 hd).1
  have div : T*Δ/T≤a*Δ/T := Nat.div_le_div_right (Nat.mul_le_mul_right Δ at')
  rw [Nat.mul_div_cancel_left Δ tp] at div
  omega

theorem card {a Δ T : ℕ} (tp : 0<T) (td : T≤Δ) : ((block a Δ T).card:ℝ)≤2*(Δ:ℝ)/T := by
  have h := Nat.add_div_le_div_add_div_add_one (a*Δ) Δ T
  have bd : (block a Δ T).card≤Δ/T+1 := by
    rw [block,Nat.card_Ioc,add_mul,one_mul]
    exact Nat.sub_le_of_le_add (h.trans_eq (by ac_rfl))
  have tp' : 0<(T:ℝ) := by exact_mod_cast tp
  have q : ((Δ/T:ℕ):ℝ)≤(Δ:ℝ)/T := (le_div_iff₀ tp').2 (by exact_mod_cast Nat.div_mul_le_self Δ T)
  have hi : (1:ℝ)≤(Δ:ℝ)/T := (one_le_div tp').2 (by exact_mod_cast td)
  apply (Nat.cast_le.2 bd).trans;push_cast;rw [mul_div_assoc];linarith

theorem per_cube {a Δ T S : ℕ} {C : ℝ} (tp : 0<T) (td : T≤Δ) (at' : T≤a) (cp : 0≤C)
    (H : ℕ→ℂ) (bound : ∀ d∈block a Δ T,‖H d‖≤C*(S:ℝ)^6/d^2) :
    (∑ d∈block a Δ T,‖H d‖)≤2*C*(S:ℝ)^6/(T*Δ) := by
  have tp' : (0:ℝ)<T := by exact_mod_cast tp
  have dp' : (0:ℝ)<Δ := by exact_mod_cast tp.trans_le td
  calc
    _ ≤ ∑ _d∈block a Δ T,C*(S:ℝ)^6/(Δ:ℝ)^2 := by
      apply sum_le_sum;intro d hd
      apply (bound _ hd).trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos dp') _)
      exact_mod_cast Nat.pow_le_pow_left (lower tp at' hd) 2
    _ = ((block a Δ T).card:ℝ)*(C*(S:ℝ)^6/(Δ:ℝ)^2) := by simp
    _ ≤ (2*(Δ:ℝ)/T)*(C*(S:ℝ)^6/(Δ:ℝ)^2) := mul_le_mul_of_nonneg_right (card tp td) (by positivity)
    _ = _ := by field_simp <;> ring

/-- For an arbitrary complex contribution on each divisor and cube,
the mean-value reduction preserves all cancellation internal to the
chosen good cube. It covers the case that all good cubes are empty. -/
theorem select {ι : Type*} (G B : Finset ι) {a Δ T S : ℕ} {C A K W X V Y : ℝ}
    (tp : 0<T) (td : T≤Δ) (at' : T≤a) (cp : 0≤C) (ap : 0≤A) (kp : 0≤K)
    (wp : 0≤W) (xp : 0<X) (vp : 0<V) (yp : 0<Y)
    (tdef : (T:ℝ)=Y^2) (pc : (G.card:ℝ)≤A*(T:ℝ)^6)
    (bc : (B.card:ℝ)≤K*(T:ℝ)^5) (side : (S:ℝ)*T≤W) (vol : W^3≤V)
    (range : V/(X*Y)≤Δ) (F : ι→ℕ→ℂ)
    (bound : ∀ i∈B,∀ d∈block a Δ T,‖F i d‖≤C*(S:ℝ)^6/d^2) :
    let orig := (T:ℝ)*∑ d∈block a Δ T,‖(∑ i∈G,F i d)+(∑ i∈B,F i d)‖
    orig≤2*K*C*X*V/Y ∨ ∃ i∈G,orig≤2*K*C*X*V/Y+A*Y^14*(∑ d∈block a Δ T,‖F i d‖) := by
  let H (i : ι) := ∑ d∈block a Δ T,‖F i d‖
  let o := (T:ℝ)*∑ d∈block a Δ T,‖(∑ i∈G,F i d)+(∑ i∈B,F i d)‖
  have tr :0<(T:ℝ) := by exact_mod_cast tp
  have dr :(0:ℝ)<Δ := by exact_mod_cast tp.trans_le td
  have raw : o≤(T:ℝ)*(∑ i∈G,H i)+(T:ℝ)*(∑ i∈B,H i) := by
    dsimp only [o,H]
    rw [←mul_add,sum_comm (s:=G),sum_comm (s:=B),←sum_add_distrib]
    gcongr with d hd
    exact (norm_add_le ..).trans (add_le_add (norm_sum_le ..) (norm_sum_le ..))
  have bad : (T:ℝ)*(∑ i∈B,H i)≤2*K*C*X*V/Y := by
    have s6 := pow_le_pow_left₀ (show (0:ℝ)≤(S:ℝ)*T by positivity) side 6
    have w6 : W^6≤V^2 := by simpa only [←pow_mul] using pow_le_pow_left₀ (pow_nonneg wp _) vol 2
    have d : V≤(Δ:ℝ)*(X*Y) := (div_le_iff₀ (mul_pos xp yp)).1 range
    calc
      _ ≤ (T:ℝ)*∑ _i∈B,2*C*(S:ℝ)^6/(T*Δ) := by
        apply mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi => per_cube tp td at' cp _ (bound i hi))) tr.le
      _ = (T:ℝ)*(B.card*(2*C*(S:ℝ)^6/(T*Δ))) := by simp
      _ ≤ (T:ℝ)*((K*(T:ℝ)^5)*(2*C*(S:ℝ)^6/(T*Δ))) := by gcongr
      _ = 2*K*C*((S:ℝ)*T)^6/((T:ℝ)*Δ) := by field_simp <;> ring
      _ ≤ 2*K*C*V^2/((T:ℝ)*Δ) := by gcongr;exact s6.trans w6
      _ = (2*K*C*V/((T:ℝ)*Δ))*V := by ring
      _ ≤ (2*K*C*V/((T:ℝ)*Δ))*((Δ:ℝ)*(X*Y)) := mul_le_mul_of_nonneg_left d (by positivity)
      _ = _ := by rw [tdef];field_simp <;> ring
  by_cases non : G.Nonempty
  · obtain ⟨i,hi,imax⟩ := G.exists_max_image H non
    right;refine ⟨i,hi,?_⟩
    have hp : 0≤H i := sum_nonneg fun _ _ => norm_nonneg _
    have best : (T:ℝ)*(∑ j∈G,H j)≤A*Y^14*H i := by
      calc
        _ ≤ (T:ℝ)*∑ _j∈G,H i := by gcongr with j hj;exact imax _ hj
        _ = (T:ℝ)*(G.card*H i) := by simp
        _ ≤ (T:ℝ)*((A*(T:ℝ)^6)*H i) := by gcongr
        _ = _ := by rw [tdef];ring
    exact (raw.trans (add_le_add best bad)).trans_eq (add_comm ..)
  · left
    rw [not_nonempty_iff_eq_empty.1 non,sum_empty,mul_zero,zero_add] at raw
    exact raw.trans bad

#print axioms select
#print axioms per_cube
#print axioms card
end ThreeCubesResearch.HBMTranslatedCubeSelection

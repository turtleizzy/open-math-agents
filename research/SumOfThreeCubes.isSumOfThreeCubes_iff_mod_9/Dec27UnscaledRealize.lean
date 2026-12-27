import Dec27UnscaledLimit

/-! Density of the normalized norms and arbitrarily high divisibility of the
remaining cubic, with no auxiliary multipliers and no denominator. -/
namespace ThreeCubesResearch.Unscaled
open Filter Topology NormGrid ThreeFactors

def error (n S : ℤ) (A D C : Vec ℤ) := 3*N n A+3*N n D+N n C-6*S

structure Result (n m S : ℤ) (A D C : Vec ℤ) : Prop where
  product : triple n A D C = base S 1
  unitA : IsCoprime m (N n A)
  unitB : IsCoprime m (N n D)
  mod : m ∣ error n S A D C

variable {n m d q c l G t₀ a b e f v x y t S : ℤ} {A D C : Vec ℤ}

theorem prod_eq (h : triple n A D C = base S 1) :
    N n A*N n D*N n C=S^3-n := by
  have e := congrArg (N n) h
  rwa [prod_norm,base_norm,one_pow,mul_one] at e

theorem Row.result (h : Row n m d q c l v x y t S A D C) : Result n m S A D C := by
  refine ⟨h.prod,h.loc.1,h.loc.2,(h.loc.1.mul_right h.loc.2).dvd_of_dvd_mul_left ?_⟩
  rw [show N n A*N n D*error n S A D C=val S (N n A) (N n D)-n by
    unfold error val
    linear_combination prod_eq h.prod]
  exact h.err.symm.dvd

theorem Chart.realize (H : Chart n m d q c l G t₀ a b e f) (nm : m≠0) (hm : 3∣m)
    {X Y : ℝ} {U : Set (ℝ × ℝ × ℝ)} (hu : IsOpen U) (hz : (X,Y,0) ∈ U) (K : ℤ) :
    ∃ S A D C, K < |S| ∧ Result n m S A D C ∧
      ((↑(N n A):ℝ)/S,(↑(N n D):ℝ)/S,(1:ℝ)/S) ∈ U := by
  let J : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1,p.2,0)
  obtain ⟨v,x,y,hv,p,mem⟩ := H.pick nm hm (hu.preimage (show Continuous J by
    unfold J;fun_prop)) ⟨(X,Y),hz⟩
  obtain ⟨g,u,ng,act⟩ := H.arrange hv p
  have F := (H.converge v x y).eventually (hu.eventually_mem mem)
  have T := large (lead_total d q c l) H.nonzero.1 (P c l*K)
  obtain ⟨J₀,hJ⟩ := eventually_atTop.mp (F.and T)
  obtain ⟨i,hi,ei⟩ := Dickson.high_mod g ng u J₀
  obtain ⟨S,A,D,C,r⟩ := act i ei
  obtain ⟨h₁,h₂⟩ := hJ i hi
  refine ⟨S,A,D,C,?_,r.result,?_⟩
  · rw [←r.total,abs_mul,abs_mul] at h₂
    exact (le_abs_self K).trans_lt (lt_of_mul_lt_mul_left h₂ (abs_nonneg _))
  rwa [←r.coords_eq p H.np]

theorem realize (hn : n≠0) (h4 : n%9≠4) (h5 : n%9≠5) (hm : m≠0)
    {X Y : ℝ} {U : Set (ℝ × ℝ × ℝ)} (hu : IsOpen U) (hz : (X,Y,0) ∈ U) (K : ℤ) :
    ∃ S A D C, K < |S| ∧ Result n (3*m) S A D C ∧
      ((↑(N n A):ℝ)/S,(↑(N n D):ℝ)/S,(1:ℝ)/S) ∈ U := by
  have h : 3*m≠0 := mul_ne_zero (by decide) hm
  obtain ⟨_,_,_,_,_,_,_,_,_,_,H⟩ := chart hn h4 h5 h
  exact H.realize h (dvd_mul_right _ _) hu hz K

#print axioms realize
end ThreeCubesResearch.Unscaled

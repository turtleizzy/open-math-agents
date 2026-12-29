import Dec26MAClusterOrbit

/-! From reciprocal divisibility data to an integral Z and a primitive
rational point on the Hesse curve at the prescribed level. -/
namespace ThreeCubesResearch.Cluster

structure Oriented (n m P v c : ℤ) : Prop where
  first : 9∣P+1
  tall : 9∣v
  unit : 3∣n → 9∣c-1
  zero : ¬3∣n → 9∣c
  residue : P∣m^4*v^6-1
  last : P^6-1=m*c*v

structure Point (n P Q d Z : ℤ) : Prop where
  den : d≠0
  nine : 9∣d
  left : IsCoprime P d
  right : IsCoprime Q d
  unit : 3∣n → 27∣3*Z-n
  zero : ¬3∣n → 3∣Z
  eq : P^3+Q^3+3*Z*P*Q*d=n*d^3

variable {n m P V b v c Q : ℤ}

theorem orient (h : Data n m P V b) :
    ∃ v c : ℤ, |v|=V ∧ Oriented n m P v c := by
  have hv : 0≤V := by have := h.pos;have := h.le;omega
  by_cases hs : 3∣n → 9∣b-1
  · exact ⟨V,b,abs_of_nonneg hv,h.first,h.tall,hs,h.zero,h.residue,h.last⟩
  push Not at hs
  have hx := h.unit hs.1
  refine ⟨-V,-b,by rw [abs_neg,abs_of_nonneg hv],h.first,dvd_neg.mpr h.tall,
    by omega,by omega,?_,?_⟩
  · rw [show (-V)^6=V^6 by ring];exact h.residue
  · rw [h.last];ring

theorem primitive (h : Oriented n m P v c) : IsCoprime P (m*v) :=
  ⟨P^5,-c,by linear_combination h.last⟩

theorem divide (h : Oriented n m P v c) (hq : Q=m^2*v^3-P^3) :
    ∃ r : ℤ, 1-Q^2=m*v*P*r ∧ 9∣r-c := by
  let E := -c+2*m*v^2*P^3-m^3*v^5
  have he : 1-Q^2=m*v*E := by
    rw [hq]
    unfold E
    linear_combination -h.last
  have hr : P∣E := by
    apply (primitive h).dvd_of_dvd_mul_left
    obtain ⟨k,hk⟩ := h.residue
    refine ⟨2*m^2*v^3*P^2-P^5-k,?_⟩
    rw [←he,hq]
    linear_combination -hk
  obtain ⟨r,hr⟩ := hr
  have hx : 9∣E+c := by
    rw [show E+c=v*(2*m*v*P^3-m^3*v^4) by unfold E;ring]
    exact dvd_mul_of_dvd_left h.tall _
  have hy := dvd_mul_of_dvd_left h.first r
  rw [add_mul,one_mul] at hy
  rw [hr] at hx he
  exact ⟨r,by rw [he];ring,by omega⟩

theorem realize (hm : m=n^2) (hn : n≠0) (hv : v≠0)
    (h : Oriented n m P v c) (hq : Q=m^2*v^3-P^3) :
    ∃ Z : ℤ, 3*Z*P*(n*v)=1-Q^2 ∧ Point n P Q (n*v) Z := by
  obtain ⟨r,hr,h9⟩ := divide h hq
  have h3 : 3∣n*r := by
    by_cases hu : 3∣n
    · exact dvd_mul_of_dvd_left hu _
    · exact dvd_mul_of_dvd_right (show 3∣r by have := h.zero hu;omega) _
  obtain ⟨Z,hz⟩ := h3
  have he : 3*Z*P*(n*v)=1-Q^2 := by rw [hr,←hz,hm];ring
  have hp : IsCoprime P (n*v) := by
    apply Mobius.restrict_right (primitive h)
    exact ⟨n,by rw [hm];ring⟩
  have hq' : Q= -(P^3)+(n*v)^2*(n*(n*v)) := by rw [hq,hm];ring
  refine ⟨Z,he,mul_ne_zero hn hv,dvd_mul_of_dvd_right h.tall _,hp,?_,?_,?_,?_⟩
  · rw [hq',show n*(n*v)=n*n*v by ring]
    rw [show (n*v)^2*(n*n*v)=(n*v)^2*n*(n*v) by ring]
    exact hp.pow_left.neg_left.add_mul_right_left _
  · intro hu
    have hx := h.unit hu
    obtain ⟨s,hs⟩ : 9∣r-1 := by omega
    obtain ⟨k,hk⟩ := hu
    exact ⟨k*s,by rw [←hz,hk];linear_combination 3*k*hs⟩
  · intro hu
    have hx := h.zero hu
    have hy := dvd_mul_of_dvd_right (show 9∣r by omega) n
    omega
  · rw [hq,hm] at he ⊢
    linear_combination ((n^2)^2*v^3-P^3)*he

#print axioms orient
#print axioms primitive
#print axioms divide
#print axioms realize
end ThreeCubesResearch.Cluster

import Dec26GUShanksOrbit

/-! Prescribing compatible conditions while constructing the integral rows. -/
namespace ThreeCubesResearch.GUShanks
open GURec

abbrev Condition := ℤ → ℤ → ℤ → ℤ → Prop

def Force (n : ℤ) (M : ℕ) (P : Condition) : Prop :=
  ∃ (r : ℤ) (U : ℕ), U∣M ∧ IsUnit ((n:ZMod U)*(n*r^3)) ∧
    ∀ {d R L : ℤ} {p : State ℤ} {k W : ℕ}, M∣W → Orbit n d R L p k W →
      d ≡ r [ZMOD (M:ℤ)] → p.x ≡ 1 [ZMOD (U:ℤ)] → R ≡ 1 [ZMOD (U:ℤ)] → P d p.x R L

variable {n a b : ℤ} {M N : ℕ} {P Q : Condition}

theorem simultaneous (c : IsCoprime a b) (u v : ℤ) :
    ∃ w : ℤ, w ≡ u [ZMOD a] ∧ w ≡ v [ZMOD b] := by
  obtain ⟨i,j,e⟩ := c
  exact ⟨v*i*a+u*j*b,Int.modEq_iff_dvd.mpr ⟨(u-v)*i,by linear_combination -u*e⟩,
    Int.modEq_iff_dvd.mpr ⟨(v-u)*j,by linear_combination -v*e⟩⟩

theorem combine {x y : ℤ} (c : IsCoprime a b) (h : x ≡ y [ZMOD a]) (j : x ≡ y [ZMOD b]) :
    x ≡ y [ZMOD a*b] := by
  rw [Int.modEq_iff_dvd] at h j ⊢
  exact c.mul_dvd h j

theorem unit_iff {r : ℤ} :
    IsUnit ((n:ZMod M)*(n*r^3)) ↔ IsCoprime (M:ℤ) (n*(n*r^3)) := by
  rw [←Int.cast_pow,←Int.cast_mul,←Int.cast_mul]
  exact ZMod.coe_int_isUnit_iff_isCoprime (n*(n*r^3)) M

theorem unit_restrict {r t : ℤ} (h : M∣N) (e : r ≡ t [ZMOD (N:ℤ)])
    (u : IsUnit ((n:ZMod M)*(n*t^3))) : IsCoprime (M:ℤ) (n*(n*r^3)) := by
  have rd : (r:ZMod M)=t := (ZMod.intCast_eq_intCast_iff ..).mpr (e.of_dvd (by exact_mod_cast h))
  rw [←unit_iff,rd]
  exact u

theorem Force.and (h : Force n M P) (j : Force n N Q) (c : M.Coprime N) :
    Force n (M*N) (fun d g R L => P d g R L ∧ Q d g R L) := by
  obtain ⟨r,u,mu,ur,f⟩ := h
  obtain ⟨t,v,nv,vt,l⟩ := j
  obtain ⟨z,x,y⟩ := simultaneous
    (show IsCoprime (M:ℤ) N by simpa [Int.isCoprime_iff_nat_coprime] using c) r t
  refine ⟨z,u*v,mul_dvd_mul mu nv,?_,?_⟩
  · rw [unit_iff,Nat.cast_mul]
    exact (unit_restrict mu x ur).mul_left (unit_restrict nv y vt)
  intro d R L p k W mw o dz g w
  rw [Nat.cast_mul] at dz g w
  exact ⟨f ((dvd_mul_right M N).trans mw) o ((dz.of_dvd (dvd_mul_right _ _)).trans x)
      (g.of_dvd (dvd_mul_right _ _)) (w.of_dvd (dvd_mul_right _ _)),
    l ((dvd_mul_left N M).trans mw) o ((dz.of_dvd (dvd_mul_left _ _)).trans y)
      (g.of_dvd (dvd_mul_left _ _)) (w.of_dvd (dvd_mul_left _ _))⟩

theorem Force.weaken (h : Force n M P) (l : ∀ d g R L, P d g R L → Q d g R L) :
    Force n M Q := by
  obtain ⟨r,u,mu,ur,f⟩ := h
  exact ⟨r,u,mu,ur,fun m o x y z => l _ _ _ _ (f m o x y z)⟩

theorem Force.realize (h : Force n M P) (hm : M≠0) (hn : n≠0) (H : ℤ) :
    ∃ (d R L : ℤ) (p : State ℤ) (k : ℕ), H<d ∧ Orbit n d R L p k M ∧ P d p.x R L := by
  obtain ⟨r,u,mu,ur,f⟩ := h
  obtain ⟨d,R,L,p,k,b,x,o,g,w⟩ := orbit hm hn mu ur H
  exact ⟨d,R,L,p,k,b,o,f (dvd_refl _) o x ((ZMod.intCast_eq_intCast_iff ..).mp (by simpa using g))
    ((ZMod.intCast_eq_intCast_iff ..).mp (by simpa using w))⟩

theorem force_regular {r : ℤ} (u : IsUnit ((n:ZMod M)*(n*r^3))) :
    Force n M (fun d g R L => d ≡ r [ZMOD (M:ℤ)] ∧ g ≡ 1 [ZMOD (M:ℤ)] ∧
      R ≡ 1 [ZMOD (M:ℤ)] ∧ L ≡ r^3+1+n [ZMOD (M:ℤ)]) := by
  refine ⟨r,M,dvd_refl _,u,?_⟩
  intro d R L p k W _ o dr g w
  refine ⟨dr,g,w,?_⟩
  calc
    L ≡ L*R*p.x [ZMOD (M:ℤ)] := by simpa using ((w.symm.mul_left L).mul g.symm)
    _ = _ := o.level
    _ ≡ r^3*1^3+1^3+n [ZMOD (M:ℤ)] := (((dr.pow 3).mul (w.pow 3)).add (g.pow 3)).add_right _
    _ = _ := by ring

#print axioms Force.and
#print axioms Force.realize
#print axioms force_regular
end ThreeCubesResearch.GUShanks

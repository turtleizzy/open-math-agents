import Dec27CRPencil

/-! A finite primitive solvability criterion for every slope of the pencil.
The bound at p is 2 v_p(3n) + 1 by Euler's identity and one-variable rescaling. -/
namespace ThreeCubesResearch.CRPencil

variable {p L : ℕ} {u v k l n d : ℤ}

private theorem depth (h : ¬(p:ℤ)^(L+1)∣d) :
    ∃ t≤L, ∃ c : ℤ, d=(p:ℤ)^t*c ∧ ¬(p:ℤ)∣c := by
  induction L with
  | zero => exact ⟨0,le_rfl,d,by simp,by simpa using h⟩
  | succ L ih =>
    by_cases a : (p:ℤ)^(L+1)∣d
    · obtain ⟨c,g⟩ := a
      refine ⟨_,le_rfl,c,g,?_⟩
      rintro ⟨z,rfl⟩
      exact h ⟨z,by rw [g,pow_succ _ (L+1),mul_assoc]⟩
    obtain ⟨t,s,b⟩ := ih a
    exact ⟨t,by omega,b⟩

theorem lift (hp : p.Prime) (f : ℤ → ℤ) (a b : ℤ)
    (eq : ∀ y : ℤ, f (k+y)=f k+d*y+b*y^2+a*y^3)
    (hd : ¬(p:ℤ)^(L+1)∣d) (e : f k ≡ n [ZMOD (p:ℤ)^(2*L+1)]) (j : ℕ) :
    ∃ k' : ℤ, f k' ≡ n [ZMOD (p:ℤ)^j] ∧ k' ≡ k [ZMOD p] := by
  obtain ⟨t,s,c,g,hc⟩ := depth hd
  let P : ℤ := (p:ℤ)^t
  have m : (p:ℤ)*P^2=(p:ℤ)^(2*t+1) := by
    rw [pow_succ (p:ℤ) (2*t),mul_comm 2 t,pow_mul]
    exact mul_comm _ _
  obtain ⟨r,hr⟩ := (e.of_dvd (show (p:ℤ)*P^2∣(p:ℤ)^(2*L+1) from by
    rw [m]; exact pow_dvd_pow _ (by omega))).dvd
  obtain ⟨x,ex⟩ := CRMixed.series hp (a:=p*(p*P*a)) (d:=p*b)
    (dvd_mul_right _ _) (dvd_mul_right _ _) hc r j
  refine ⟨k+p*P*x,?_,?_⟩
  · apply Int.modEq_iff_dvd.mpr
    rw [eq,g]
    change (p:ℤ)^j∣n-(f k+P*c*(p*P*x)+b*(p*P*x)^2+a*(p*P*x)^3)
    rw [show n-(f k+P*c*(p*P*x)+b*(p*P*x)^2+a*(p*P*x)^3)=
      (p:ℤ)*P^2*(r-(p*(p*P*a)*x^3+p*b*x^2+c*x)) by linear_combination hr]
    exact dvd_mul_of_dvd_right ex.dvd _
  exact Int.modEq_iff_dvd.mpr ⟨-P*x,by ring⟩

def dk (u v k l : ℤ) := 3*(u*(u*k)^2+v*(v*k+l)^2)
def dl (v k l : ℤ) := 3*((v*k+l)^2+l^2)

theorem euler (u v k l : ℤ) :
    k*dk u v k l + l*dl v k l=3*F u v k l := by unfold dk dl F;ring

theorem finite_lift (hp : p.Prime) (h : ¬(p:ℤ)^(L+1)∣3*n)
    (s : At u v n p (2*L+1)) (j : ℕ) : At u v n p j := by
  obtain ⟨k,l,e,t⟩ := s
  by_cases a : (p:ℤ)^(L+1)∣dk u v k l
  · have b : ¬(p:ℤ)^(L+1)∣dl v k l := by
      intro z
      apply h
      have d := dvd_add (dvd_mul_of_dvd_right a k) (dvd_mul_of_dvd_right z l)
      rw [euler] at d
      simpa using dvd_add d ((e.of_dvd (pow_dvd_pow _ (show L+1≤2*L+1 by omega))).mul_left 3).dvd
    obtain ⟨l',g,vv⟩ := lift hp (F u v k) 2 (3*(v*k+2*l)) (k:=l)
      (fun y => by unfold F dl;ring) b e j
    exact ⟨k,l',g,fun i r => t i (by simpa using dvd_add r vv.dvd)⟩
  obtain ⟨k',g,vv⟩ := lift hp (fun x => F u v x l) (u^3+v^3)
    (3*(u^2*(u*k)+v^2*(v*k+l))) (k:=k) (fun y => by unfold F dk;ring) a e j
  exact ⟨k',l,g,fun i => t (by simpa using dvd_add i vv.dvd)⟩

def precision (n : ℤ) (p : ℕ) := 2*(3*n).natAbs.factorization p+1

def Test (u v n : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℤ)∣42*n → At u v n p (precision n p)

theorem criterion (h : IsCoprime u v) (hn : n≠0) :
    CRMixed.LocalPairs (F u v) n ↔ Test u v n := by
  refine ⟨fun r p hp _ => r p hp _,?_⟩
  intro r p hp j
  by_cases d : (p:ℤ)∣42*n
  · apply finite_lift hp _ (r p hp d)
    intro z
    have nn : (3*n).natAbs≠0 := Int.natAbs_ne_zero.mpr (mul_ne_zero (by decide) hn)
    exact Nat.pow_succ_factorization_not_dvd nn hp
      (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr z)
  exact outside h hp d j

#print axioms lift
#print axioms finite_lift
#print axioms criterion
end ThreeCubesResearch.CRPencil

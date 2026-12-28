import Dec28EBTangentMod

namespace ThreeCubesResearch.QuadraticContact

private theorem clear {n B D A K d : ℚ}
    (u : n*(1-d)*K^2=B^3*D) (j : B*D*(d+d^2)=3*A) :
    B*D*(n*K^2-B^3*D)*(2*n*K^2-B^3*D)=3*A*n^2*K^4 := by
  rw [←u,←j]
  ring

private theorem transfer {x z P Q n a p d u : ℚ}
    (r : p*Q=P) (h : u*(p^3-1)=3*p)
    (e : a^3*low p 0 u = n*(1-d))
    (f : x=a*(d^2+(1+0*p^2)*d+(-p*0^2+p^2*u)))
    (g : z=a*(p*d^2+(p*1-0)*d+(-p^2*0^2-u))) :
    let B := P*x-Q*z
    let D := P^3-Q^3
    let K := P^3+Q^3
    B*D*(n*K^2-B^3*D)*(2*n*K^2-B^3*D)=3*(P*Q*(Q^2*x+P^2*z))*n^2*K^4 := by
  dsimp only
  apply clear (d:=d)
  · rw [←e,←r,f,g]
    unfold low
    ring
  rw [←r,f,g]
  linear_combination a*Q^4*(p^3+1)*(d+d^2)*h

theorem Output.tangent_excluded {n x z : ℤ} {a p σ u d : ℚ}
    (o : Output n x z a p σ 0 u d) (h : 3∣n) (j : ¬9∣n)
    (xz : ¬3∣x ∧ ¬3∣z ∧ ¬3∣x+z) : False := by
  obtain ⟨rfl,t⟩ := o.form.tangent o.constant
  obtain ⟨P,Q,_,cp,r⟩ := BinaryContact.primitive p
  have yy := transfer r t o.level o.axis o.other
  apply QuadraticContact.tangent_excluded h j xz cp
  dsimp only at yy ⊢
  exact_mod_cast yy

#print axioms Output.tangent_excluded

end ThreeCubesResearch.QuadraticContact

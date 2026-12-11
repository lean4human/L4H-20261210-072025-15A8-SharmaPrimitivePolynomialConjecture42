-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.ArithUnits.SharmaPrimitivePolynomialRefutation

open D5.S3.ArithUnits.SharmaPrimitivePolynomialRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  apply D5.S3.ArithUnits.SharmaPrimitivePolynomialRefutation.result
  unfold claimFor
  intro p hp hodd K hField hFintype hChar hcard lam hlam
  unfold PrimitiveLambda at hlam
  have hPolynomial :
      sourcePolynomial (p := p) SourceLeadingCoefficient lam =
        Polynomial.X ^ p + Polynomial.X + Polynomial.C lam := by
    change Polynomial.C ((1 : ℕ) : K) * Polynomial.X ^ p + Polynomial.X +
      Polynomial.C lam = Polynomial.X ^ p + Polynomial.X + Polynomial.C lam
    simp
  simpa only [SourcePrimitivePolynomial, hPolynomial] using
    (h p hp hodd K hcard lam hlam)

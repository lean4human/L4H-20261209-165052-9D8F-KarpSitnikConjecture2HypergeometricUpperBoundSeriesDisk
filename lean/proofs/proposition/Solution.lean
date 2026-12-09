-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Analytic.KarpSitnikLuke.UpperResult

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  simpa only [wishpool_target_prop, KarpSitnikLukeUpper.hyper,
    KarpSitnikLukeUpper.term, KarpSitnikLukeUpper.pochRatio,
    KarpSitnikLukeUpper.gammaProduct,
    D5.S3.Analytic.KarpSitnikLuke.UpperResult.claim,
    D5.S3.Analytic.KarpSitnikLuke.UpperResult.gammaProduct,
    D5.S3.Analytic.KarpSitnikLuke.Result.hyper,
    D5.S3.Analytic.KarpSitnikLuke.Result.hyperTerm,
    D5.S3.Analytic.HypergeometricShiftTuran.TwoBlockResult.pochRatio]
    using D5.S3.Analytic.KarpSitnikLuke.UpperResult.result

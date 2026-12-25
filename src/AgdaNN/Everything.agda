{-# OPTIONS --without-K --safe #-}

-- Every module of this library; `make check` type-checks it, and
-- `make layout` checks that no module is missing.  Not named plain
-- `Everything`, which agda-reals already has.
module AgdaNN.Everything where

import UAT.Act.Base
import UAT.Act.Diff
import UAT.Act.DiffEst
import UAT.Act.ELU
import UAT.Act.ExpSmooth
import UAT.Act.Gated
import UAT.Act.Layer
import UAT.Act.Leshno
import UAT.Act.Logistic
import UAT.Act.Piecewise
import UAT.Act.ReLULike
import UAT.Act.Rescale
import UAT.Act.Ridge
import UAT.Act.RidgeSum
import UAT.Act.Shallow
import UAT.Act.SiLU
import UAT.Act.Sigmoidal
import UAT.Act.SinSmooth
import UAT.Act.Smooth
import UAT.Act.SmoothApprox
import UAT.Act.Smoothing
import UAT.Act.Softplus
import UAT.Act.Substitute
import UAT.Act.Sum
import UAT.Act.Tower
import UAT.Act.Transfer
import UAT.Base
import UAT.Family
import UAT.Graph.Base
import UAT.Graph.Converse
import UAT.Graph.ConverseNet
import UAT.Graph.Digits
import UAT.Graph.GridArr
import UAT.Graph.GridNet
import UAT.Graph.MPNN
import UAT.Graph.Match
import UAT.Graph.Perm
import UAT.Graph.Ref
import UAT.Graph.RefMP
import UAT.Graph.RefRounds
import UAT.Graph.WL
import UAT.Net.Deep
import UAT.Net.Graph
import UAT.Net.Set
import UAT.Net.Shallow
import UAT.Net.Transformer
import UAT.PL.Histogram
import UAT.PL.Interval
import UAT.PL.Lattice
import UAT.PL.Product
import UAT.Poly.Bernstein
import UAT.Poly.Ryser
import UAT.ReLU.Box
import UAT.ReLU.Interval
import UAT.Series
import UAT.Set
import UAT.SetD
import UAT.Transformer.Bounded
import UAT.Transformer.Chain
import UAT.Transformer.Embed
import UAT.Transformer.Equivariant
import UAT.Transformer.Layout
import UAT.Transformer.Mark
import UAT.Transformer.Positional
import UAT.Transformer.Target
import UAT.Transformer.Width
import Upstream.Complete
import Upstream.Derivative.MeanValue
import Upstream.Derivative.Primitive
import Upstream.Derivative.Riemann
import Upstream.Field.Modulus

import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 27
Title "例15.3：共通部分の像の反例"

Introduction "平方写像で二つの異なる一点集合を考えます。右辺にだけ現れる具体的な値 1 を使います。"

/-- 例15.3：共通部分の像の反例。 -/
Statement : TextII.squareMap '' (({-1} : Set ℝ) ∩ {1}) ≠ TextII.squareMap '' ({-1} : Set ℝ) ∩ TextII.squareMap '' ({1} : Set ℝ) := by
  Hint "二つの集合が等しいと仮定します。"
  intro h
  Hint "前二問の所属を組み合わせ、右辺の元 1 を得ます。"
  have hy : (1 : ℝ) ∈ TextII.squareMap '' ({-1} : Set ℝ) ∩ TextII.squareMap '' ({1} : Set ℝ) := ⟨TextII.squareImageMinusOne, TextII.squareImageOne⟩
  Hint "集合の等号を使って左辺の所属に書き換えます。"
  rw [← h] at hy
  Hint "共通部分に属する入力 x を取り出します。"
  rcases hy with ⟨x, hx, heq⟩
  Hint "x は -1 だけの一点集合に属します。"
  have h1 : x = -1 := Set.mem_singleton_iff.mp hx.1
  Hint "x は 1 だけの一点集合にも属します。"
  have h2 : x = 1 := Set.mem_singleton_iff.mp hx.2
  Hint "同じ x が -1 と 1 の両方に等しいことは矛盾です。"
  linarith

NewTheorem TextII.squareImageMinusOne TextII.squareImageOne

Conclusion "一般の写像では逆向きの包含が成立しないことを示しました。"

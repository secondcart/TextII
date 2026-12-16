import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 27
Title "例15.3：共通部分の像の反例"

Introduction "平方写像で二つの異なる一点集合を考えます。右辺にだけ現れる具体的な値 1 を使います。"

/-- 例15.3：共通部分の像の反例。 -/
Statement : TextII.squareMap '' (({-1} : Set ℝ) ∩ {1}) ≠ TextII.squareMap '' ({-1} : Set ℝ) ∩ TextII.squareMap '' ({1} : Set ℝ) := by
  Hint "二つの集合が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "前二問の所属を組み合わせ、右辺の元 1 を得ます。"
  Hint (hidden := true) "入力例：`have hy : (1 : ℝ) ∈ TextII.squareMap '' (\\{-1} : Set ℝ) ∩ TextII.squareMap '' (\\{1} : Set ℝ) := ⟨TextII.squareImageMinusOne, TextII.squareImageOne⟩`。変数名は画面に合わせてください。"
  have hy : (1 : ℝ) ∈ TextII.squareMap '' ({-1} : Set ℝ) ∩ TextII.squareMap '' ({1} : Set ℝ) := ⟨TextII.squareImageMinusOne, TextII.squareImageOne⟩
  Hint "集合の等号を使って左辺の所属に書き換えます。"
  Hint (hidden := true) "入力例：`rw [← h] at hy`。変数名は画面に合わせてください。"
  rw [← h] at hy
  Hint "共通部分に属する入力 x を取り出します。"
  Hint (hidden := true) "入力例：`rcases hy with ⟨x, hx, heq⟩`。変数名は画面に合わせてください。"
  rcases hy with ⟨x, hx, heq⟩
  Hint (strict := true) "x は -1 だけの一点集合に属します。"
  Hint (hidden := true) "入力例：`have h1 : x = -1 := Set.mem_singleton_iff.mp hx.1`。変数名は画面に合わせてください。"
  have h1 : x = -1 := Set.mem_singleton_iff.mp hx.1
  Hint (strict := true) "x は 1 だけの一点集合にも属します。"
  Hint (hidden := true) "入力例：`have h2 : x = 1 := Set.mem_singleton_iff.mp hx.2`。変数名は画面に合わせてください。"
  have h2 : x = 1 := Set.mem_singleton_iff.mp hx.2
  Hint "同じ x が -1 と 1 の両方に等しいことは矛盾です。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewTheorem TextII.squareImageMinusOne TextII.squareImageOne

Conclusion "一般の写像では逆向きの包含が成立しないことを示しました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの集合が等しいと仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 前二問の所属を組み合わせ、右辺の元 1 を得ます。 Lean：`have hy : (1 : ℝ) ∈ TextII.squareMap '' ({-1} : Set ℝ) ∩ TextII.squareMap '' ({1} : Set ℝ) := ⟨TextII.squareImageMinusOne, TextII.squareImageOne⟩`\n3. 等式または同値を用いて書き換える。 集合の等号を使って左辺の所属に書き換えます。 Lean：`rw [← h] at hy`\n4. 仮定を分解し、必要な証人や条件を取り出す。 共通部分に属する入力 x を取り出します。 Lean：`rcases hy with ⟨x, hx, heq⟩`\n5. 後で利用する中間結果を証明する。 x は -1 だけの一点集合に属します。 Lean：`have h1 : x = -1 := Set.mem_singleton_iff.mp hx.1`\n6. 後で利用する中間結果を証明する。 x は 1 だけの一点集合にも属します。 Lean：`have h2 : x = 1 := Set.mem_singleton_iff.mp hx.2`\n7. 線形の等式・不等式から結論を導く。 同じ x が -1 と 1 の両方に等しいことは矛盾です。 Lean：`linarith`"

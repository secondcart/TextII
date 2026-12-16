import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 27
Title "共通部分の像の反例"

Introduction "
1 と −1 は異なるのに平方は一致します。像を取るときにどの情報が失われるか、この二つの入力で調べましょう。

平方写像で二つの異なる一点集合を考えます。右辺にだけ現れる具体的な値 1 を使います。
"

/-- 共通部分の像の反例。 -/
Statement : TextII.squareMap '' (({-1} : Set ℝ) ∩ {1}) ≠ TextII.squareMap '' ({-1} : Set ℝ) ∩ TextII.squareMap '' ({1} : Set ℝ) := by
  Hint (strict := true) "二つの集合が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "前二問の所属を組み合わせ、右辺の元 1 を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hy := And.intro TextII.squareImageMinusOne TextII.squareImageOne`"
  have hy := And.intro TextII.squareImageMinusOne TextII.squareImageOne
  Hint (strict := true) "両方の像に属するという連言を、共通部分への所属に戻します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← Set.mem_inter_iff] at {hy}`"
  rw [← Set.mem_inter_iff] at hy
  Hint (strict := true) "仮定の等号を逆向きに使い、共通部分の像に戻します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {h}] at {hy}`"
  rw [← h] at hy
  Hint (strict := true) "共通部分に属する入力 x を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hy} with ⟨x, hx, heq⟩`"
  rcases hy with ⟨x, hx, heq⟩
  Hint (strict := true) "{x} は -1 だけの一点集合に属します。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : {x} = -1 := Set.mem_singleton_iff.mp {hx}.1`"
  have h1 : x = -1 := Set.mem_singleton_iff.mp hx.1
  Hint (strict := true) "{x} は 1 だけの一点集合にも属します。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : {x} = 1 := Set.mem_singleton_iff.mp {hx}.2`"
  have h2 : x = 1 := Set.mem_singleton_iff.mp hx.2
  Hint (strict := true) "同じ {x} が -1 と 1 の両方に等しいことは矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.squareImageMinusOne TextII.squareImageOne

Conclusion "
### 紙の証明
−1 と 1 の平方はどちらも 1 なので、二つの一点集合の像には共通の元 1 があります。一方、元の一点集合どうしは交わりません。共通部分の像には 1 が入らず、等式は破れます。
"

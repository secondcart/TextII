import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 5
Title "単射は共通部分を保つ"

Introduction "
二つの像に共通の値があっても、それを生む入力は同じでしょうか。第15回の包含は使えます。等式を直接与える定理はこの問題では使わず、単射性が必要になる向きを確かめましょう。
"

/-- 単射は共通部分を保つ。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  Hint "集合の等号を双方向の包含に分けます。"
  Hint (hidden := true) "入力例　`apply Set.Subset.antisymm`"
  apply Set.Subset.antisymm
  Hint "共通部分の一つの入力はどちらの集合でも使えます。第15回の包含を探しましょう。"
  Hint (hidden := true) "入力例　`exact TextII.imageInterSubset {f} {S} {T}`"
  exact TextII.imageInterSubset f S T
  Hint "逆向きでは、二つの像に共通の出力を取ります。"
  Hint (hidden := true) "入力例　`intro y hy`"
  intro y hy
  Hint "それぞれの像から、入力と所属と出力の等式を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hy} with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩`"
  rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
  Hint (strict := true) "同じ出力に至る二つの等式を、一方の向きを逆にしてつなぎます。"
  Hint (hidden := true) (strict := true) "入力例　`have he : {f} {s} = {f} {t} := {hsy}.trans {hty}.symm`"
  have he : f s = f t := hsy.trans hty.symm
  Hint (strict := true) "単射性を使って入力どうしの等号に戻します。"
  Hint (hidden := true) (strict := true) "入力例　`have hst : {s} = {t} := {hf} {he}`"
  have hst : s = t := hf he
  Hint "二つ目の集合への所属を、一つ目の入力についての事実に書き換えます。"
  Hint (hidden := true) "入力例　`rw [← {hst}] at {ht}`"
  rw [← hst] at ht
  Hint "一つの入力に両方の所属と出力の等式を添えましょう。"
  Hint (hidden := true) "入力例　`exact ⟨{s}, ⟨{hs}, {ht}⟩, {hsy}⟩`"
  exact ⟨s, ⟨hs, ht⟩, hsy⟩

NewTheorem TextII.reviewRationalSquareLogical
DisabledTheorem TextII.imageInterOfInjective

Conclusion "
### 紙の証明
共通部分の像の元には `S` と `T` の両方に入る入力があるので、二つの像に入ります。逆に両方の像に入る `y` について、`s ∈ S`、`t ∈ T` で `f s = y = f t` となるものを取ります。単射性から `s = t` なので、`s` は共通部分に属し、`y` を与えます。
"

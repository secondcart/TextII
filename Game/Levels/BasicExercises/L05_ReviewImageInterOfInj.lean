import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 5
Title "単射なら像の共通部分の等式が成立"

Introduction "
集合への作用から写像の性質を読み取ります。「すべての集合について」と言われたとき、特に一点集合に適用すると、元についての情報を取り出せます。

第15ワールドの要素追跡を復習します。一方向の包含は単射性なしで成立します。
"

/-- 単射なら像の共通部分の等式が成立。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  Hint (strict := true) "相互包含を示します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.Subset.antisymm`"
  apply Set.Subset.antisymm
  Hint (strict := true) "常に成立する包含を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.imageInterSubset {f} {S} {T}`"
  exact TextII.imageInterSubset f S T
  Hint (strict := true) "逆方向の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y hy`"
  intro y hy
  Hint (strict := true) "二つの像から原像を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hy} with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩`"
  rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
  Hint (strict := true) "二つの原像が同じ値に写ることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`have he : {f} {s} = {f} {t} := {hsy}.trans {hty}.symm`"
  have he : f s = f t := hsy.trans hty.symm
  Hint (strict := true) "単射性で元の等号に戻します。途中で使う `{s} = {t}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hst : {s} = {t} := {hf} {he}`"
  have hst : s = t := hf he
  Hint (strict := true) "{t} が {T} に入るという仮定の {t} を {s} に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {hst}] at {ht}`"
  rw [← hst] at ht
  Hint (strict := true) "共通部分に属する原像を示します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{s}, ⟨{hs}, {ht}⟩, {hsy}⟩`"
  exact ⟨s, ⟨hs, ht⟩, hsy⟩

NewTheorem TextII.reviewRationalSquareLogical

Conclusion "
### 紙の証明
共通部分の元の像は両方の像に入る。逆に両方の像に入る元を取ると、S と T のそれぞれに原像がある。単射性でその二つは一致するので、共通部分に原像がある。
"

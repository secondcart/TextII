import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 24
Title "単射なら共通部分の像で等号"

Introduction "
逆像では同じ入力 x を追えます。像では同じ y を生む入力が一つとは限りません。二つの証人を同一視できる条件を探します。

逆向きの包含では別々の入力が現れます。単射性により同じ入力だと示せます。
"

/-- 単射なら共通部分の像で等号。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  Hint (strict := true) "双方向の包含を示します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.Subset.antisymm`"
  apply Set.Subset.antisymm
  Hint (strict := true) "前問で証明済みの包含を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.imageInterSubset {f} {S} {T}`"
  exact TextII.imageInterSubset f S T
  Hint (strict := true) "逆方向：二つの像の共通部分に属する y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y hy`"
  intro y hy
  Hint (strict := true) "二つの入力 s,t とそれぞれの所属・等号を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hy} with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩`"
  rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
  Hint (strict := true) "二つの出力は同じ {y} に等しいので一致します。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : {f} {s} = {f} {t} := {hsy}.trans {hty}.symm`"
  have heq : f s = f t := hsy.trans hty.symm
  Hint (strict := true) "単射性を使って入力の等号を得ます。途中で使う `{s} = {t}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hst : {s} = {t} := {hf} {heq}`"
  have hst : s = t := hf heq
  Hint (strict := true) "{t} が {T} に入るという仮定の {t} を {s} に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {hst}] at {ht}`"
  rw [← hst] at ht
  Hint (strict := true) "同じ入力 {s} が両方の集合に属するので証人として使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{s}, ⟨{hs}, {ht}⟩, {hsy}⟩`"
  exact ⟨s, ⟨hs, ht⟩, hsy⟩

NewTheorem TextII.imageInterSubset

Conclusion "
### 証明を振り返る
二つの像に共通する値の原像をそれぞれ選ぶと、単射性により同じ入力になります。これで共通部分の中に証人が得られます。
"

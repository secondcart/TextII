import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 24
Title "単射なら共通部分の像で等号"

Introduction "
第23問の逆向きでは、同じ y に対して S の中と T の中で別々に入力が見つかります。第14回の単射性があれば、一つの入力にまとめられるのはなぜでしょうか。
"

/-- 単射なら共通部分の像で等号。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Injective f) (S T : Set α) : f '' (S ∩ T) = f '' S ∩ f '' T := by
  Hint "双方向の包含を示します。"
  Hint (hidden := true) "入力例　`apply Set.Subset.antisymm`"
  apply Set.Subset.antisymm
  Hint "こちらの向きは、第23問の `TextII.imageInterSubset` で示せます。単射性を使うのは逆向きです。"
  Hint (hidden := true) "入力例　`exact TextII.imageInterSubset {f} {S} {T}`"
  exact TextII.imageInterSubset f S T
  Hint "逆方向：二つの像の共通部分に属する y を取ります。"
  Hint (hidden := true) "入力例　`intro y hy`"
  intro y hy
  Hint "二つの入力 s,t とそれぞれの所属・等号を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hy} with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩`"
  rcases hy with ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
  Hint (strict := true) "二つの出力は同じ {y} に等しいので一致します。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : {f} {s} = {f} {t} := {hsy}.trans {hty}.symm`"
  have heq : f s = f t := hsy.trans hty.symm
  Hint (strict := true) "二つの証人の出力が一致しました。仮定 {hf} から入力について何が言えますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hst : {s} = {t} := {hf} {heq}`"
  have hst : s = t := hf heq
  Hint "{t} が {T} に入るという仮定の {t} を {s} に書き換えます。"
  Hint (hidden := true) "入力例　`rw [← {hst}] at {ht}`"
  rw [← hst] at ht
  Hint "同じ入力 {s} が両方の集合に属するので証人として使います。"
  Hint (hidden := true) "入力例　`exact ⟨{s}, ⟨{hs}, {ht}⟩, {hsy}⟩`"
  exact ⟨s, ⟨hs, ht⟩, hsy⟩

NewTheorem TextII.imageInterSubset

Conclusion "
### 証明を振り返る
二つの像に共通する値の原像をそれぞれ選ぶと、単射性により同じ入力になります。これで共通部分の中に証人が得られます。

### 紙で考える課題

平方写像以外で、`f '' (S ∩ T) ≠ f '' S ∩ f '' T` となる例を作りましょう。定義域が `{1, 2}`、終域が `{a}` の写像で試してください。なぜ第19問の逆像では同じ問題が起きないのでしょうか。
"

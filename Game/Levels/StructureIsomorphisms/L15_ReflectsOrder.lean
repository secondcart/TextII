import Game.Doc.Support
import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 15
Title "全順序を定義域とする単射は順序を反映する"

Introduction "
順序を保つことは、入力での比較から出力での比較を導くことです。逆に出力から入力へ戻るには何が必要か、半順序と全順序を比べます。

全射性はまだ不要です。定義域の全順序性・終域の反対称性・単射性・順序保存が重要です。
"

/-- 全順序を定義域とする単射は順序を反映する。 -/
Statement {α β : Type*} [LinearOrder α] [PartialOrder β] (f : α → β) (hf : Function.Injective f) (hm : Monotone f) (x y : α) (hxy : f x ≤ f y) : x ≤ y := by
  Hint (strict := true) "反対の大小関係を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra hn`"
  by_contra hn
  Hint (strict := true) "定義域の全順序性から逆向きの狭義不等式が従います。"
  Hint (hidden := true) (strict := true) "入力例　`have hyx : {y} < {x} := lt_of_not_ge {hn}`"
  have hyx : y < x := lt_of_not_ge hn
  Hint (strict := true) "順序保存を使って終域で逆向きの不等式を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hfyx : {f} {y} ≤ {f} {x} := {hm} (le_of_lt {hyx})`"
  have hfyx : f y ≤ f x := hm (le_of_lt hyx)
  Hint (strict := true) "終域の反対称性を使います。途中で使う `{f} {x} = {f} {y}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he : {f} {x} = {f} {y} := le_antisymm {hxy} {hfyx}`"
  have he : f x = f y := le_antisymm hxy hfyx
  Hint (strict := true) "単射性で元の等号に戻ります。途中で使う `{x} = {y}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : {x} = {y} := {hf} {he}`"
  have heq : x = y := hf he
  Hint (strict := true) "元の等号から広義不等式を得て矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hn} (le_of_eq {heq})`"
  exact hn (le_of_eq heq)

NewTheorem TextII.idReverseNotPreserving le_of_eq

Conclusion "
### 証明を振り返る
x ≤ y が偽なら全順序性から y < x です。単調性から f y ≤ f x も得られ、仮定と合わせると出力は等しくなります。これは単射性に反します。
"

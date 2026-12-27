import Game.Doc.Support
import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 15
Title "全順序からの順序を保つ単射は順序を反映する"

Introduction "
第14問の反例では、出発側に比較できない二元がありました。定義域が全順序なら、順序を保つ単射は順序も反映するでしょうか。

終域には半順序だけを仮定します。`hf` は単射性、`hm` は順序の保存です。
"

/-- 全順序からの順序を保つ単射は順序を反映する。 -/
Statement {α β : Type*} [LinearOrder α] [PartialOrder β] (f : α → β) (hf : Function.Injective f) (hm : Monotone f) (x y : α) (hxy : f x ≤ f y) : x ≤ y := by
  Hint "元の順序で `x ≤ y` が成り立たないと仮定しましょう。"
  Hint (hidden := true) "入力例　`by_contra hn`"
  by_contra hn
  Hint (strict := true) "全順序では、否定した比較から逆向きの狭義不等式が得られます。"
  Hint (hidden := true) (strict := true) "入力例　`have hyx : {y} < {x} := lt_of_not_ge {hn}`"
  have hyx : y < x := lt_of_not_ge hn
  Hint (strict := true) "順序の保存で、像の間に逆向きの不等式を作りましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hfyx : {f} {y} ≤ {f} {x} := {hm} (le_of_lt {hyx})`"
  have hfyx : f y ≤ f x := hm (le_of_lt hyx)
  Hint (strict := true) "像が両向きに比較できました。終域の反対称性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`have he : {f} {x} = {f} {y} := le_antisymm {hxy} {hfyx}`"
  have he : f x = f y := le_antisymm hxy hfyx
  Hint (strict := true) "等しい出力から、元の二数の等号を取り出しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : {x} = {y} := {hf} {he}`"
  have heq : x = y := hf he
  Hint "その等号から、最初に否定した不等式を示せます。"
  Hint (hidden := true) "入力例　`exact {hn} (le_of_eq {heq})`"
  exact hn (le_of_eq heq)

NewTheorem TextII.idReverseNotPreserving le_of_eq

Conclusion "
### 証明を振り返る
`x ≤ y` が成り立たなければ、全順序性から `y < x` です。保存と反対称性から `f x = f y`、単射性から `x = y` が従い、矛盾します。

ここで `by_contra` が扱う `x ≤ y` は `LinearOrder` によって判定できます。任意の命題に対する古典論理の排中律を持ち込む必要はありません。
"

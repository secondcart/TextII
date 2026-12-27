import Game.Doc.Support
import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 9
Title "等号だけの関係は半順序"

Introduction "
順序を保つ全単射なら、いつでも順序を反映するでしょうか。まず `Bool` の二つの値を、等しいときだけ比較できるようにします。

`TextII.eqOrder x y` は `x = y` です。第12回で学んだ半順序の三条件を調べましょう。
"

/-- 等号だけの関係は半順序。 -/
Statement : TextII.RelRefl TextII.eqOrder ∧ TextII.RelAntisymm TextII.eqOrder ∧ TextII.RelTrans TextII.eqOrder := by
  Hint "反射性、反対称性、推移性の三つに分けましょう。"
  Hint (hidden := true) "入力例　`refine ⟨?_, ?_, ?_⟩`"
  refine ⟨?_, ?_, ?_⟩
  Hint "反射性を調べる元を一つ受け取ります。"
  Hint (hidden := true) "入力例　`intro x`"
  intro x
  Hint "同じ元どうしの比較を、等号の反射性で示せます。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl
  Hint "二元と、両向きの比較を受け取ります。"
  Hint (hidden := true) "入力例　`intro x y hxy hyx`"
  intro x y hxy hyx
  Hint "最初の比較を等号として読むと何が得られますか。"
  Hint (hidden := true) "入力例　`exact {hxy}`"
  exact hxy
  Hint "推移性を調べる三元と、隣り合う二つの比較を受け取ります。"
  Hint (hidden := true) "入力例　`intro x y z hxy hyz`"
  intro x y z hxy hyz
  Hint "二つの等号を、共通の元でつなぎましょう。"
  Hint (hidden := true) "入力例　`exact Eq.trans {hxy} {hyz}`"
  exact Eq.trans hxy hyz

NewDefinition TextII.eqOrder
NewTheorem TextII.shiftOrderIsoApply Eq.trans

Conclusion "
### 証明を振り返る
等号の三つの性質から半順序が得られます。異なる二元 `false` と `true` はどちらの向きにも比較できないので、この順序は全順序ではありません。
"

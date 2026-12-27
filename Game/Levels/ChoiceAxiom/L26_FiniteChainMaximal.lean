import Game.Doc.Support
import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 26
Title "有限で空でない族に極大元を見つける"

Introduction "
第25問では極大元を仮定しました。`Fin 3` の部分集合の族なら、極大元の存在そのものに鎖の仮定が要るでしょうか。
"

/-- 有限で空でない族に極大元を見つける。 -/
Statement (C : Set (Set (Fin 3))) (hne : C.Nonempty) : ∃ M : Set (Fin 3), Maximal (fun X => X ∈ C) M := by
  Hint (strict := true) "有限型の部分集合全体も有限です。`Set.toFinite` でその中の族の有限性を用意します。"
  Hint (hidden := true) (strict := true) "入力例　`have hfin : {C}.Finite := Set.toFinite {C}`"
  have hfin : C.Finite := Set.toFinite C
  Hint "有限性と非空性を `Set.Finite.exists_maximal` に渡しましょう。"
  Hint (hidden := true) "入力例　`exact Set.Finite.exists_maximal {hfin} {hne}`"
  exact Set.Finite.exists_maximal hfin hne

NewTheorem Set.Finite.exists_maximal Set.toFinite TextII.finiteChainMaximal
DisabledTheorem TextII.finiteChainMaximal

Conclusion "
### 証明を振り返る
`Fin 3` の部分集合は 8 個しかないので、どの族も有限です。空でなければ、元の個数が最も多い集合は真に拡大できません。この議論に鎖の仮定は要りません。
"

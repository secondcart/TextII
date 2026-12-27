import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 27
Title "空の鎖も含めて真部分集合の上界を探す"

Introduction "
鎖の上界を `Fin 3` 全体にしてしまうと、真部分集合という条件が破れます。鎖が空の場合にも、条件を満たす上界が見つかりますか。
"

/-- 空の鎖も含めて真部分集合の上界を探す。 -/
Statement (C : Set (Set (Fin 3))) (hSub : C ⊆ TextII.properThree) (hChain : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) : ∃ M ∈ TextII.properThree, ∀ X ∈ C, X ⊆ M := by
  Hint (strict := true) "鎖の非空性について場合を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hne : {C}.Nonempty`"
  by_cases hne : C.Nonempty
  Hint (strict := true) "非空の枝では、第26問で鎖の極大元を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.finiteChainMaximal {C} {hne} with ⟨M, hM⟩`"
  rcases TextII.finiteChainMaximal C hne with ⟨M, hM⟩
  Hint "その極大元が真部分集合だと示すには、鎖への所属と `{hSub}` を使います。"
  Hint (hidden := true) "入力例　`refine ⟨{M}, {hSub} {hM}.1, ?_⟩`"
  refine ⟨M, hSub hM.1, ?_⟩
  Hint "第25問で、鎖の極大元を上界にできます。"
  Hint (hidden := true) "入力例　`exact TextII.chainMaximalUpper {C} {hChain} {M} {hM}`"
  exact TextII.chainMaximalUpper C hChain M hM
  Hint "空の枝では、第23問で確かめた真部分集合を候補にしましょう。"
  Hint (hidden := true) "入力例　`refine ⟨∅, TextII.properThreeEmpty, ?_⟩`"
  refine ⟨∅, TextII.properThreeEmpty, ?_⟩
  Hint "上界の条件を示すため、鎖の元を一つ仮定します。"
  Hint (hidden := true) "入力例　`intro X hX`"
  intro X hX
  Hint "その元と所属を組にすると、どの仮定に矛盾しますか。"
  Hint (hidden := true) "入力例　`exact False.elim ({hne} ⟨{X}, {hX}⟩)`"
  exact False.elim (hne ⟨X, hX⟩)

NewTheorem TextII.properChainBound
DisabledTheorem TextII.properChainBound

Conclusion "
### 紙の証明
`by_cases` で排中律を使い、鎖に元があるかどうかで分けます。非空なら第26問で極大元を取り、第25問でそれが上界だと分かります。これは鎖に属するので真部分集合です。鎖が空なら、包含を確かめる相手がありません。第23問で真部分集合と示した空集合を上界にできます。
"

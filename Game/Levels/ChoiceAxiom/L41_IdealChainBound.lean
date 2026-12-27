import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 41
Title "真のイデアルの鎖に上界を与える"

Introduction "
第27問と同じく、鎖が空の場合も扱います。第38問の合併が使えない場合には、第33問のどの集合が役立つでしょうか。

`hSub : C ⊆ TextII.properIdeals` が、各集合は真のイデアルだという証明を与えます。第24問と同じく `hC.total` で比較する部分は、第35問を経て第38問の中に入っています。
"

/-- 真のイデアルの鎖に上界を与える。 -/
Statement {R : Type*} [CommRing R] [Nontrivial R] (C : Set (Set R)) (hSub : C ⊆ TextII.properIdeals) (hC : IsChain (fun I J : Set R => I ≤ J) C) : ∃ M ∈ TextII.properIdeals, ∀ J ∈ C, J ⊆ M := by
  Hint (strict := true) "合併を使うために必要な非空性で場合を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hne : {C}.Nonempty`"
  by_cases hne : C.Nonempty
  Hint "非空の枝では合併を候補にし、真のイデアルであることと、上界であることに分けます。"
  Hint (hidden := true) "入力例　`refine ⟨⋃₀ {C}, ?_, ?_⟩`"
  refine ⟨⋃₀ C, ?_, ?_⟩
  Hint "第38問に `{hSub}` をそのまま渡せます。鎖の条件と非空性もそろっています。"
  Hint (hidden := true) "入力例　`exact TextII.chainUnionProper {C} {hSub} {hC} {hne}`"
  exact TextII.chainUnionProper C hSub hC hne
  Hint "上界であることを調べるため、鎖の元を一つ取ります。"
  Hint (hidden := true) "入力例　`intro J hJ`"
  intro J hJ
  Hint "第39問の包含にどの所属証明を渡せますか。"
  Hint (hidden := true) "入力例　`exact TextII.idealUnionBound {C} {J} {hJ}`"
  exact TextII.idealUnionBound C J hJ
  Hint "空の枝では、第33問で真のイデアルと確かめた集合を使いましょう。"
  Hint (hidden := true) "入力例　`refine ⟨(\{0} : Set {R}), TextII.zeroProperIdeal, ?_⟩`"
  refine ⟨({0} : Set R), TextII.zeroProperIdeal, ?_⟩
  Hint "上界の条件を開き、鎖に属する集合があると仮定します。"
  Hint (hidden := true) "入力例　`intro J hJ`"
  intro J hJ
  Hint "鎖の元が一つあれば、非空性の否定に矛盾します。"
  Hint (hidden := true) "入力例　`exact False.elim ({hne} ⟨{J}, {hJ}⟩)`"
  exact False.elim (hne ⟨J, hJ⟩)

NewDefinition TextII.properIdeals
NewTheorem TextII.idealChainBound
DisabledTheorem TextII.idealChainBound

Conclusion "
### 証明を振り返る
`by_cases` で排中律を使いました。非空なら、第38問で合併が真のイデアルとなり、第39問で上界になります。空なら合併に 0 が入らないので、第33問の零イデアルを使います。空の鎖には、包含を確かめる相手がありません。
"

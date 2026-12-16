import Game.Topics.ChoiceAxiom

open Set
open scoped Classical

World "ChoiceAxiom"
Level 41
Title "任意の真のイデアルの鎖は上界を持つ"

Introduction "
可換環の真のイデアルを、0 を含み、加法と環の元による乗法で閉じ、1 を含まない集合として扱います。二つの元を同じイデアルに入れるところで鎖の条件が効きます。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- 任意の真のイデアルの鎖は上界を持つ。 -/
Statement {R : Type*} [CommRing R] [Nontrivial R] (C : Set (Set R)) (hSub : C ⊆ TextII.properIdeals) (hC : IsChain (fun I J : Set R => I ≤ J) C) : ∃ M ∈ TextII.properIdeals, ∀ J ∈ C, J ⊆ M := by
  Hint (strict := true) "鎖が非空かどうかを調べます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hne : {C}.Nonempty`"
  by_cases hne : C.Nonempty
  Hint (strict := true) "非空の場合は合併を上界の候補とします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨⋃₀ {C}, ?_, ?_⟩`"
  refine ⟨⋃₀ C, ?_, ?_⟩
  Hint (strict := true) "目標は `⋃₀ {C} ∈ TextII.properIdeals` です。合併は真のイデアルです。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.chainUnionProper {C} (fun J hJ => {hSub} hJ) {hC} {hne}`"
  exact TextII.chainUnionProper C (fun J hJ => hSub hJ) hC hne
  Hint (strict := true) "鎖の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro J hJ`"
  intro J hJ
  Hint (strict := true) "目標は `{J} ⊆ ⋃₀ {C}` です。合併は各元を含みます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.idealUnionBound {C} {J} {hJ}`"
  exact TextII.idealUnionBound C J hJ
  Hint (strict := true) "空の場合は零イデアルを上界に選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨(\{0} : Set {R}), TextII.zeroProperIdeal, ?_⟩`"
  refine ⟨({0} : Set R), TextII.zeroProperIdeal, ?_⟩
  Hint (strict := true) "鎖の元を取ったと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro J hJ`"
  intro J hJ
  Hint (strict := true) "空の鎖に元があることは矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim ({hne} ⟨{J}, {hJ}⟩)`"
  exact False.elim (hne ⟨J, hJ⟩)

NewDefinition TextII.properIdeals
NewTheorem TextII.nonChainUnionNotIdeal

Conclusion "
### 証明を振り返る
鎖が空でなければ合併を、空なら零イデアルを上界にできます。空の鎖では合併も空になり 0 を含まないため、別の上界が必要です。
"

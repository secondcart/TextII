import Game.Topics.ChoiceAxiom

open Set
open scoped Classical

World "ChoiceAxiom"
Level 27
Title "全ての鎖が上界を持つ"

Introduction "
包含で並べた集合族のうち、どの二つを取っても一方が他方を含むものを鎖と呼びます。鎖の中の極大元が鎖全体の上界になる理由を考えます。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- 全ての鎖が上界を持つ。 -/
Statement (C : Set (Set (Fin 3))) (hSub : C ⊆ TextII.properThree) (hChain : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) : ∃ M ∈ TextII.properThree, ∀ X ∈ C, X ⊆ M := by
  Hint (strict := true) "非空の場合と空の場合を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hne : {C}.Nonempty`"
  by_cases hne : C.Nonempty
  Hint (strict := true) "非空の場合は極大元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.finiteChainMaximal {C} {hne} with ⟨M, hM⟩`"
  rcases TextII.finiteChainMaximal C hne with ⟨M, hM⟩
  Hint (strict := true) "{M} は鎖の元なので真部分集合全体にも属します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{M}, {hSub} {hM}.1, ?_⟩`"
  refine ⟨M, hSub hM.1, ?_⟩
  Hint (strict := true) "鎖の極大元は鎖の上界になります。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.chainMaximalUpper {C} {hChain} {M} {hM}`"
  exact TextII.chainMaximalUpper C hChain M hM
  Hint (strict := true) "空の場合は空集合を上界に選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨∅, TextII.properThreeEmpty, ?_⟩`"
  refine ⟨∅, TextII.properThreeEmpty, ?_⟩
  Hint (strict := true) "任意の鎖の元を取ったと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro X hX`"
  intro X hX
  Hint (strict := true) "鎖が非空でないという仮定に矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim ({hne} ⟨{X}, {hX}⟩)`"
  exact False.elim (hne ⟨X, hX⟩)

NewTheorem TextII.finiteChainMaximal

Conclusion "
### 紙の証明
鎖が空なら空集合が上界となる。空でなければ有限なので極大元 M がある。鎖の各元は M と比較でき、M より真に大きいことはないので M に含まれる。M 自身が求める真部分集合である。
"

import Game.Topics.Maps

World "Maps"
Level 4
Title "グラフでは出力がただ一つ存在する"

Introduction "
第3問のグラフで、第一成分 a を固定します。第二成分の候補は何個ありますか。`∃!` は「ただ一つ存在する」という意味です。候補を挙げ、条件を満たすことと、ほかの候補もそれに等しいことを示します。
"

/-- グラフでは出力がただ一つ存在する。 -/
Statement {α β : Type*} (f : α → β) (a : α) : ∃! b : β, (a, b) ∈ TextII.graphOf f := by
  Hint "入力 {a} と対になる出力の候補は何でしょうか。まず候補を挙げ、所属と一意性を残しましょう。"
  Hint (hidden := true) "入力例　`refine ⟨{f} {a}, ?_, ?_⟩`"
  refine ⟨f a, ?_, ?_⟩
  Hint "グラフの所属条件に選んだ候補を入れると、左右に同じ値が並びます。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl
  Hint "別の候補 b と所属の証明を取ります。"
  Hint (hidden := true) "入力例　`intro b hb`"
  intro b hb
  Hint "目標は `{b} = {f} {a}` です。等号の向きを逆にします。"
  Hint (hidden := true) "入力例　`exact {hb}.symm`"
  exact hb.symm

Conclusion "
### 証明を振り返る
入力 a に対して `f a` がグラフ上の相手です。別の候補 b も `f a = b` を満たすので、等号を逆に読めば `b = f a` です。第2問のように、異なる入力がこの出力を共有することはあります。
"

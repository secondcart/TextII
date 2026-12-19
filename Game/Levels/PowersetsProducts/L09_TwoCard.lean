import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 9
Title "冪集合から元の候補を取り出す"

Introduction "
有限集合の冪集合の元 S を一つ取り、さらに S の元 x を取ります。x がもとの集合の元に限られることを、包含と列挙された有限集合への所属を使って示しましょう。有限集合の所属にも、第6回の集合と同様に挿入した元との等号か、残りの集合への所属か、という選言が現れます。
"

/-- 冪集合から元の候補を取り出す。 -/
Statement (S : Finset ℕ) (hS : S ∈ TextII.two.powerset) (x : ℕ) (hx : x ∈ S) : x = 1 ∨ x = 2 := by
  Hint "冪集合への所属を仮定の側で包含に書き換えます。"
  Hint (hidden := true) "入力例　`rw [Finset.mem_powerset] at {hS}`"
  rw [Finset.mem_powerset] at hS
  Hint (strict := true) "包含を x の所属に適用して、もとの有限集合への所属を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have ht : {x} ∈ TextII.two := {hS} {hx}`"
  have ht : x ∈ TextII.two := hS hx
  Hint "取り出した所属条件で、有限集合の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.two at {ht}`"
  unfold TextII.two at ht
  Hint "列挙された有限集合への所属を、挿入と一点集合の二つの定理で等号の選言に直します。"
  Hint (hidden := true) "入力例　`rw [Finset.mem_insert, Finset.mem_singleton] at {ht}`"
  rw [Finset.mem_insert, Finset.mem_singleton] at ht
  Hint "得られた選言をゴールに使います。"
  Hint (hidden := true) "入力例　`exact {ht}`"
  exact ht

NewTheorem Finset.mem_insert

Conclusion "
### 証明を振り返る
S はもとの集合の部分集合なので、S のどの元も 1 または 2 です。したがって、1 と 2 のそれぞれを含めるかどうかで四つの部分集合ができます。有限集合の具体的な列挙は紙でも確かめられます。

### 紙で考える課題
集合 A = {1, 2, 3} の部分集合を要素数 0、1、2、3 ごとにすべて書き出し、全部で何個あるか確かめましょう。また、A の列挙で 1 をもう一度書いても部分集合の個数が変わらない理由を説明しましょう。
"

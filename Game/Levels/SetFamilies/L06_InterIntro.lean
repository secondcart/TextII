import Game.Topics.SetFamilies

World "SetFamilies"
Level 6
Title "共通部分への所属：任意の添字"

Introduction "
一つの添字だけでは足りません。任意の添字に対する所属条件を示します。

ここで示すのは `x ∈ ⋂ i, A i` です。
"

/-- 共通部分への所属：任意の添字。 -/
Statement {α ι : Type*} (A : ι → Set α) (x : α) (h : ∀ i, x ∈ A i) : x ∈ (⋂ i, A i) := by
  Hint (strict := true) "共通部分への所属を、各添字での所属を問う全称命題にします。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Set.mem_iInter]`"
  rw [Set.mem_iInter]
  Hint (strict := true) "すべての添字に共通する証明にするため、特定の値を選ばず添字を固定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro i`"
  intro i
  Hint (strict := true) "仮定はどの添字でも使えます。いま取った添字を渡しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h} {i}`"
  exact h i

Conclusion "
### 証明を振り返る
任意に指定された添字での所属が示せるので、全称命題が成立します。これが共通部分への所属に必要な条件のすべてです。
"

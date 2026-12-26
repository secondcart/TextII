import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 2
Title "絞った後の集合は元の集合に含まれる"

Introduction "
第1問で提出の条件を別の条件に変えると、出席者以外の人が加わることはあるでしょうか。
"

/-- 絞った後の集合は元の集合に含まれる。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) : TextII.restrictSet A P ⊆ A := by
  Hint "絞った後の集合に属する元を一つ取り、その所属を仮定しましょう。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "`{hx}` は二つの条件をまとめた証明です。範囲への所属を与えるのはどちらですか。"
  Hint (hidden := true) "入力例　`exact {hx}.1`"
  exact hx.1

NewTheorem TextII.restrictSetSubset
DisabledTheorem TextII.restrictSetSubset

Conclusion "
### 証明を振り返る
`hx.1` は `x ∈ A` の証明です。`P x` の内容には触れず、どんな条件で絞っても `A` の部分集合になると分かりました。
"

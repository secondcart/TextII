import Game.Topics.SetOperations

World "SetOperations"
Level 14
Title "論理版De Morganを補集合に応用する"

Introduction "
前二問は任意の U に関する補集合でした。ここでは型全体に対する二つの法則を、第2回で証明した論理版の De Morgan の法則から導きます。
"

/-- 論理版De Morganを補集合に応用する。 -/
Statement {α : Type*} (A B : Set α) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ ∧ (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := by
  Hint "和集合の補集合についての等式と、共通部分の補集合についての等式を分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "和集合の式を、任意の元が左右に入る条件の同値にします。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "和集合への所属は選言です。選言を否定する De Morgan の法則を使います。"
  Hint (hidden := true) "入力例　`exact TextII.deMorganOr ({x} ∈ {A}) ({x} ∈ {B})`"
  exact TextII.deMorganOr (x ∈ A) (x ∈ B)
  Hint "次は共通部分の式です。同じく、元ごとに条件を比べます。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "共通部分への所属は連言です。今度は連言の否定についての法則が使えます。"
  Hint (hidden := true) "入力例　`exact TextII.deMorganAnd ({x} ∈ {A}) ({x} ∈ {B})`"
  exact TextII.deMorganAnd (x ∈ A) (x ∈ B)

NewTheorem TextII.relativeDeMorganInter

Conclusion "
### 証明を振り返る
集合版の法則は、外延性と論理版の法則から導けます。和集合の補集合の等式には排中律が不要です。共通部分の補集合の等式では、連言の否定から選言を導く向きで利用した論理版の定理を通じて古典論理を使います。
"

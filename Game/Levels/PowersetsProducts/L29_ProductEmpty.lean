import Game.Doc.CoreObjects
import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 29
Title "空集合との直積"

Introduction "
任意の集合 A と空集合との直積は空集合です。第二成分を選べないためです。外延性を一段だけ適用し、連言と `False` の問題に変換します。
"

/-- 空集合との直積。 -/
Statement {α β : Type*} (A : Set α) : Set.prod A (∅ : Set β) = (∅ : Set (α × β)) := by
  Hint "外延性で任意の順序対 p の所属を比較します。"
  Hint (hidden := true) "入力例　`ext p`"
  ext p
  Hint "同値を二方向に分けます。最初は `{p} ∈ {A}.prod ∅ → {p} ∈ ∅` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "直積への所属条件を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "第二成分の条件は `False` なので矛盾です。"
  Hint (hidden := true) "入力例　`exact {h}.2`"
  exact h.2
  Hint "逆方向では `False` を仮定します。"
  Hint (hidden := true) "入力例　`intro hf`"
  intro hf
  Hint "矛盾から任意の命題が従います。"
  Hint (hidden := true) "入力例　`exact False.elim {hf}`"
  exact False.elim hf

NewTheorem Subtype.ext «trans»
NewDefinition Trans.trans

Conclusion "
### 紙の証明
仮に直積に元があると、その第二成分は空集合に属さなくてはなりません。これは不可能なので直積に元はありません。外延性によって直積は空集合と一致します。

次の回以降の分岐に備えて、二つの値の等式から部分型の元の等式を作る `Subtype.ext` と、中間の元を介して関係をつなぐ `trans` も解放します。例えば等式 h : x = y と k : y = z があれば `h.trans k` は x = z の証明になります。今回は使用する必要はありません。

### 紙で考える課題
空集合どうしの直積は何でしょうか。一般に A × B が空集合になるのはどのようなときでしょうか。必要条件と十分条件の両方を、成分を選べるかどうかから説明しましょう。
"

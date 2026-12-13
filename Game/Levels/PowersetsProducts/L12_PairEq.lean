import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 12
Title "順序対の等号と成分の等号"

Introduction "順序対が等しいことは、対応する二成分がそれぞれ等しいことと同値です。congrArg f h は等号 h の両辺に関数 f を適用します。"

/-- 順序対の等号と成分の等号。表示された命題を証明してください。 -/
Statement {α β : Type*} (a c : α) (b d : β) : ((a, b) : α × β) = (c, d) ↔ a = c ∧ b = d := by
  Hint "両方向を証明します。"
  constructor
  Hint "順序対の等号を仮定します。"
  intro h
  Hint "二つの成分の等号を別々に証明します。"
  constructor
  Hint "第一成分を取り出す関数を h の両辺に適用します。"
  exact congrArg (fun p : α × β => p.1) h
  Hint "第二成分を取り出す関数を h の両辺に適用します。"
  exact congrArg (fun p : α × β => p.2) h
  Hint "逆方向では成分ごとの等号が仮定です。"
  intro h
  Hint "連言を二つの等号に分解します。"
  rcases h with ⟨hac, hbd⟩
  Hint "c を a に置き換えます。"
  subst c
  Hint "d を b に置き換えます。"
  subst d
  Hint "同じ順序対どうしの等号です。"
  rfl

NewTheorem congrArg

Conclusion "集合の等号とは異なり、順序対の等号は成分を比較します。"

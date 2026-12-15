import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 12
Title "演習26.3(2)-A：第一代表元の取り替え"

Introduction "積を含む等式では分配法則による整理と、同値関係の書き換えを分けます。"

/-- 演習26.3(2)-A：第一代表元の取り替え。 -/
Statement (p p' q : TextII.IntPair) (h : TextII.intRel p p') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q) := by
  Hint "仮定を交差和にします。"
  change p.1 + p'.2 = p.2 + p'.1 at h
  Hint "積の同値性を展開します。"
  change (p.1 * q.1 + p.2 * q.2) + (p'.1 * q.2 + p'.2 * q.1) = (p.1 * q.2 + p.2 * q.1) + (p'.1 * q.1 + p'.2 * q.2)
  Hint "左辺を交差和の積として整理します。"
  have hl : (p.1 * q.1 + p.2 * q.2) + (p'.1 * q.2 + p'.2 * q.1) = (p.1 + p'.2) * q.1 + (p.2 + p'.1) * q.2 := by ring
  Hint "右辺も同じ形に整理します。"
  have hr : (p.1 * q.2 + p.2 * q.1) + (p'.1 * q.1 + p'.2 * q.2) = (p.2 + p'.1) * q.1 + (p.1 + p'.2) * q.2 := by ring
  Hint "両辺を整理した形に書き換えます。"
  rw [hl, hr, h]

NewDefinition TextII.intMulPair
NewTheorem TextII.intAddFive

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

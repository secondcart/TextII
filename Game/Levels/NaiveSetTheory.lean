import Game.Levels.NaiveSetTheory.L01_MemRestrict
import Game.Levels.NaiveSetTheory.L02_RestrictSubset
import Game.Levels.NaiveSetTheory.L03_RestrictIntro
import Game.Levels.NaiveSetTheory.L04_SmallPositive
import Game.Levels.NaiveSetTheory.L05_SmallNegative
import Game.Levels.NaiveSetTheory.L06_SmallOutside
import Game.Levels.NaiveSetTheory.L07_TypedComprehension
import Game.Levels.NaiveSetTheory.L08_GraphMem
import Game.Levels.NaiveSetTheory.L09_GraphPower
import Game.Levels.NaiveSetTheory.L10_RussellSelf
import Game.Levels.NaiveSetTheory.L11_RussellContradiction
import Game.Levels.NaiveSetTheory.L12_NoRussell
import Game.Levels.NaiveSetTheory.L13_UnrestrictedRussell
import Game.Levels.NaiveSetTheory.L14_UnrestrictedImpossible
import Game.Levels.NaiveSetTheory.L15_UnrestrictedUniversal
import Game.Levels.NaiveSetTheory.L16_BoundedMem
import Game.Levels.NaiveSetTheory.L17_BoundedSubset
import Game.Levels.NaiveSetTheory.L18_BoundedNoSelf
import Game.Levels.NaiveSetTheory.L19_BoundedIff
import Game.Levels.NaiveSetTheory.L20_BoundedNotMem
import Game.Levels.NaiveSetTheory.L21_BoundedBoth
import Game.Levels.NaiveSetTheory.L22_ToyMembership
import Game.Levels.NaiveSetTheory.L23_ToyNoSelf
import Game.Levels.NaiveSetTheory.L24_ToyBounded
import Game.Levels.NaiveSetTheory.L25_ToyBoth
import Game.Levels.NaiveSetTheory.L26_NoUniversal
import Game.Levels.NaiveSetTheory.L27_RussellDirect

World "NaiveSetTheory"
Title "第22回　素朴な集合論の限界"
Introduction "
集合を形成する条件と存在の違いを学び、Russellの逆理と限定された集合形成を証明します。
"
Conclusion "
範囲を限定すると、逆理を導く議論は、作った集合が元の集合に属さないという結論に変わりました。

次に学べるのは第23回「ZFCの公理を眺める」です。
"

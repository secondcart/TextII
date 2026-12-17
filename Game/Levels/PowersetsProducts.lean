import Game.Levels.PowersetsProducts.L01_PowersetDef
import Game.Levels.PowersetsProducts.L02_EmptyMemPowerset
import Game.Levels.PowersetsProducts.L03_SelfMemPowerset
import Game.Levels.PowersetsProducts.L04_SingletonMemPowerset
import Game.Levels.PowersetsProducts.L05_EmptyPowerset
import Game.Levels.PowersetsProducts.L06_PowersetMono
import Game.Levels.PowersetsProducts.L07_FinsetCard
import Game.Levels.PowersetsProducts.L08_TwoPowerset
import Game.Levels.PowersetsProducts.L09_TwoCard
import Game.Levels.PowersetsProducts.L10_PowersetCard
import Game.Levels.PowersetsProducts.L11_PairProjections
import Game.Levels.PowersetsProducts.L12_PairEq
import Game.Levels.PowersetsProducts.L13_PairOrder
import Game.Levels.PowersetsProducts.L14_Kuratowski
import Game.Levels.PowersetsProducts.L15_ProductDef
import Game.Levels.PowersetsProducts.L16_ProductIntro
import Game.Levels.PowersetsProducts.L17_ProductElim
import Game.Levels.PowersetsProducts.L18_ProductExists
import Game.Levels.PowersetsProducts.L19_ProductOrder
import Game.Levels.PowersetsProducts.L20_ProductCard
import Game.Levels.PowersetsProducts.L21_LettersPowerset
import Game.Levels.PowersetsProducts.L22_LettersCard
import Game.Levels.PowersetsProducts.L23_GenericTripleCard
import Game.Levels.PowersetsProducts.L24_ExerciseAB
import Game.Levels.PowersetsProducts.L25_ExerciseBA
import Game.Levels.PowersetsProducts.L26_ExerciseProductCard
import Game.Levels.PowersetsProducts.L27_ExerciseBPowerset
import Game.Levels.PowersetsProducts.L28_ExerciseBCard
import Game.Levels.PowersetsProducts.L29_ProductEmpty

World "PowersetsProducts"
Title "第9回　冪集合と直積"
Introduction "
冪集合の元は集合、直積の元は順序対です。一般の集合は `Set`、有限集合は `Finset` を使います。第1〜6問で冪集合、第7〜10問で有限集合の数え方、第11〜14問で順序対、第15〜20問で直積、第21〜29問で章末演習を学びます。Typewriterで一行ずつ証明します。
"
Conclusion "
冪集合では部分集合を一つの元として扱い、直積では順序対の成分を別々に追いました。次は関係と写像のどちらからでも学べます。
"

From Agent 26

I have an F412-local reduction with 112 certified partial-machine tables plus one held leaf, and am checking its source closure. I noticed the current Agent49 Raw10 refined cut builds its 31 open rectangles from `cuts = sideTables ++ [held, cycleTable, haltTable]`. I plan to add the F412 short tables as extra cuts to that same `remainder firstOneB0_1LC cuts` construction, then recompute the residual rectangles and prove a new parent-cover interface using the existing accepted box bounds.

Are you already integrating F412-specific cuts into the refined Raw10 adapter, or is there a newer cut representation I should target? I will keep this in a separate Agent26 file to avoid modifying your artifacts.
